use super::{Arc, Channel, CommandError, CommandExit, CommandIdentity, ManagedCommand, Shared};
use std::time::Duration;
use tokio::sync::{OwnedSemaphorePermit, Semaphore, mpsc, oneshot};
use tokio::task::JoinSet;
use tokio::time::Instant;

/// Finite backpressure wait ceiling when a command has no explicit execution
/// deadline (`deadline: None`), preventing unbounded stalls on deadlocked readers.
const DEFAULT_BACKPRESSURE_WAIT: Duration = Duration::from_secs(2);

/// One held output chunk. Its byte, subscriber and command-record permits remain
/// until dropped, including while a caller is writing it to an HTTP transport.
pub struct CommandOutput {
    channel: Channel,
    bytes: Arc<[u8]>,
    _bytes: OwnedSemaphorePermit,
    _subscriber: Arc<OwnedSemaphorePermit>,
    _record: Option<Arc<Shared>>,
}

impl CommandOutput {
    #[must_use]
    pub const fn channel(&self) -> Channel {
        self.channel
    }

    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub enum OutputEvent {
    Data(CommandOutput),
    End(CommandExit),
}

pub struct CommandSubscription {
    data: mpsc::Receiver<CommandOutput>,
    end: Option<oneshot::Receiver<Result<CommandExit, CommandError>>>,
    pub(super) slot: Arc<OwnedSemaphorePermit>,
    pub(super) record: Arc<Shared>,
}

impl CommandSubscription {
    /// Cancellation-safe receive. Queued bytes always precede the terminal
    /// result; channel closure or eviction can never fabricate a successful End.
    pub async fn next(&mut self) -> Option<Result<OutputEvent, CommandError>> {
        if let Some(data) = self.data.recv().await {
            return Some(Ok(OutputEvent::Data(data)));
        }
        let end = self.end.as_mut()?;
        let result = end.await.unwrap_or(Err(CommandError::Unavailable));
        self.end.take();
        Some(result.map(OutputEvent::End))
    }
}

struct Subscriber {
    id: u64,
    data: mpsc::Sender<CommandOutput>,
    end: Option<oneshot::Sender<Result<CommandExit, CommandError>>>,
    bytes: Arc<Semaphore>,
    slot: Arc<OwnedSemaphorePermit>,
    max_output_bytes: usize,
}

impl Subscriber {
    fn finish(&mut self, result: Result<CommandExit, CommandError>) {
        if let Some(end) = self.end.take() {
            let _ = end.send(result);
        }
    }
}

#[derive(Default)]
pub(super) struct Subscribers {
    next_id: u64,
    live: Vec<Subscriber>,
    terminal: Option<Result<CommandExit, CommandError>>,
}

struct PublishTarget {
    id: u64,
    data: mpsc::Sender<CommandOutput>,
    bytes: Arc<Semaphore>,
    slot: Arc<OwnedSemaphorePermit>,
    max_output_bytes: usize,
}

impl Subscribers {
    fn publish_targets(&mut self) -> Vec<PublishTarget> {
        self.live.retain(|subscriber| !subscriber.data.is_closed());
        self.live
            .iter()
            .map(|subscriber| PublishTarget {
                id: subscriber.id,
                data: subscriber.data.clone(),
                bytes: Arc::clone(&subscriber.bytes),
                slot: Arc::clone(&subscriber.slot),
                max_output_bytes: subscriber.max_output_bytes,
            })
            .collect()
    }

    fn finish_subscriber(&mut self, id: u64, result: Result<CommandExit, CommandError>) {
        if let Some(pos) = self.live.iter().position(|sub| sub.id == id) {
            let mut subscriber = self.live.swap_remove(pos);
            subscriber.finish(result);
        }
    }

    pub(super) fn finish(&mut self, result: Result<CommandExit, CommandError>) {
        // Preserve the first failure; later wait/EOF cannot repair a lost stream.
        if self.terminal.is_some() {
            return;
        }
        self.terminal = Some(result);
        for mut subscriber in self.live.drain(..) {
            subscriber.finish(result);
        }
    }
}

/// Publish output to all live subscribers using async backpressure bounded by
/// `deadline`, avoiding non-waiting `try_send` (`CommandError::Lagged`) drops on
/// burst output while never deadlocking past the command's execution deadline.
pub(super) async fn publish_with_backpressure(
    shared: &Arc<Shared>,
    channel: Channel,
    bytes: Vec<u8>,
    deadline: Option<Instant>,
) {
    let targets = {
        let mut streams = shared
            .streams
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        streams.publish_targets()
    };
    if targets.is_empty() {
        return;
    }
    let failed = publish_to_targets(targets, Some(shared), channel, bytes, deadline).await;
    if !failed.is_empty() {
        let mut streams = shared
            .streams
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for (id, result) in failed {
            streams.finish_subscriber(id, result);
        }
    }
}

async fn publish_single_target(
    target: PublishTarget,
    shared: Option<Arc<Shared>>,
    channel: Channel,
    full: Arc<[u8]>,
    deadline: Option<Instant>,
) -> Option<(u64, Result<CommandExit, CommandError>)> {
    if target.max_output_bytes == 0 {
        return None;
    }
    let effective_deadline =
        deadline.or_else(|| Instant::now().checked_add(DEFAULT_BACKPRESSURE_WAIT));
    let mut offset = 0;
    while offset < full.len() || (full.is_empty() && offset == 0) {
        let end = (offset + target.max_output_bytes).min(full.len());
        let chunk: Arc<[u8]> = if offset == 0 && end == full.len() {
            Arc::clone(&full)
        } else {
            full[offset..end].into()
        };
        let Ok(count) = u32::try_from(chunk.len()) else {
            return Some((target.id, Err(CommandError::Lagged)));
        };
        match wait_and_send(
            &target,
            shared.as_ref(),
            channel,
            chunk,
            count,
            effective_deadline,
        )
        .await
        {
            Ok(()) => {}
            Err(SendOutcome::Closed) => {
                return Some((target.id, Err(CommandError::Unavailable)));
            }
            Err(SendOutcome::TimedOut) => {
                return Some((target.id, Err(CommandError::Lagged)));
            }
        }
        if full.is_empty() {
            break;
        }
        offset = end;
    }
    None
}

async fn publish_to_targets(
    mut targets: Vec<PublishTarget>,
    shared: Option<&Arc<Shared>>,
    channel: Channel,
    bytes: Vec<u8>,
    deadline: Option<Instant>,
) -> Vec<(u64, Result<CommandExit, CommandError>)> {
    let full: Arc<[u8]> = bytes.into();
    if targets.len() == 1 {
        let target = targets.pop().expect("len == 1");
        return publish_single_target(target, shared.map(Arc::clone), channel, full, deadline)
            .await
            .into_iter()
            .collect();
    }
    let mut set = JoinSet::new();
    for target in targets {
        let shared = shared.map(Arc::clone);
        let full = Arc::clone(&full);
        set.spawn(publish_single_target(
            target, shared, channel, full, deadline,
        ));
    }
    let mut failed = Vec::new();
    while let Some(joined) = set.join_next().await {
        if let Ok(Some(err)) = joined {
            failed.push(err);
        }
    }
    failed
}

enum SendOutcome {
    Closed,
    TimedOut,
}

async fn wait_and_send(
    target: &PublishTarget,
    shared: Option<&Arc<Shared>>,
    channel: Channel,
    chunk: Arc<[u8]>,
    count: u32,
    deadline: Option<Instant>,
) -> Result<(), SendOutcome> {
    let sleep_deadline = async {
        match deadline {
            Some(at) => tokio::time::sleep_until(at).await,
            None => std::future::pending().await,
        }
    };
    tokio::pin!(sleep_deadline);
    let permit = tokio::select! {
        biased;
        () = &mut sleep_deadline => return Err(SendOutcome::TimedOut),
        () = target.data.closed() => return Err(SendOutcome::Closed),
        res = Arc::clone(&target.bytes).acquire_many_owned(count) => {
            res.map_err(|_| SendOutcome::Closed)?
        }
    };
    let output = CommandOutput {
        channel,
        bytes: chunk,
        _bytes: permit,
        _subscriber: Arc::clone(&target.slot),
        _record: shared.map(Arc::clone),
    };
    tokio::select! {
        biased;
        () = &mut sleep_deadline => Err(SendOutcome::TimedOut),
        res = target.data.send(output) => res.map_err(|_| SendOutcome::Closed),
    }
}

impl ManagedCommand {
    /// New output only, or a retained terminal result; no full-history replay.
    /// Each subscriber has its own byte/chunk budget; publishers wait with
    /// async backpressure bounded by the command deadline instead of dropping
    /// burst output as `Lagged`.
    /// # Errors
    /// Rejects stale identity, exhausted subscriber capacity or poisoned state.
    pub fn subscribe(
        &self,
        identity: CommandIdentity,
    ) -> Result<CommandSubscription, CommandError> {
        self.check(identity)?;
        let mut streams = self
            .shared
            .streams
            .lock()
            .map_err(|_| CommandError::Unavailable)?;
        streams
            .live
            .retain(|subscriber| !subscriber.data.is_closed());
        let slot = Arc::new(
            Arc::clone(&self.shared.subscriber_slots)
                .try_acquire_owned()
                .map_err(|_| CommandError::ResourceExhausted)?,
        );
        let (data_tx, data) = mpsc::channel(self.shared.limits.queued_chunks);
        let (end_tx, end) = oneshot::channel();
        let id = streams.next_id;
        streams.next_id = streams.next_id.wrapping_add(1);
        let mut subscriber = Subscriber {
            id,
            data: data_tx,
            end: Some(end_tx),
            bytes: Arc::new(Semaphore::new(self.shared.limits.output_bytes)),
            slot: Arc::clone(&slot),
            max_output_bytes: self.shared.limits.output_bytes,
        };
        if let Some(result) = streams.terminal {
            subscriber.finish(result);
        } else {
            streams.live.push(subscriber);
        }
        Ok(CommandSubscription {
            data,
            end: Some(end),
            slot,
            record: Arc::clone(&self.shared),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[tokio::test]
    async fn burst_32mib_stream_delivers_all_bytes_without_lagged() {
        const TOTAL_BYTES: usize = 32 * 1024 * 1024;
        const CHUNK_BYTES: usize = 512 * 1024;
        const BUF_BYTES: usize = 1024 * 1024;
        const {
            assert!(crate::command::DEFAULT_OUTPUT_BUFFER_BYTES >= 16 * 1024 * 1024);
        }

        let slot_sem = Arc::new(Semaphore::new(1));
        let slot = Arc::new(slot_sem.acquire_owned().await.unwrap());
        let (data_tx, mut data_rx) = mpsc::channel(4);
        let (end_tx, end_rx) = oneshot::channel::<Result<CommandExit, CommandError>>();
        let bytes_sem = Arc::new(Semaphore::new(BUF_BYTES));
        let target_template = PublishTarget {
            id: 1,
            data: data_tx,
            bytes: bytes_sem,
            slot,
            max_output_bytes: BUF_BYTES,
        };

        let writer = tokio::spawn(async move {
            let mut sent = 0usize;
            while sent < TOTAL_BYTES {
                let len = CHUNK_BYTES.min(TOTAL_BYTES - sent);
                let target = PublishTarget {
                    id: target_template.id,
                    data: target_template.data.clone(),
                    bytes: Arc::clone(&target_template.bytes),
                    slot: Arc::clone(&target_template.slot),
                    max_output_bytes: target_template.max_output_bytes,
                };
                let failed = publish_to_targets(
                    vec![target],
                    None,
                    Channel::Stdout,
                    vec![b'a'; len],
                    Some(Instant::now() + Duration::from_secs(30)),
                )
                .await;
                assert!(
                    failed.is_empty(),
                    "32 MiB burst must never produce CommandError::Lagged: {failed:?}"
                );
                sent += len;
            }
            drop(target_template);
            let _ = end_tx.send(Ok(CommandExit {
                code: 0,
                signal: None,
                core_dumped: false,
            }));
        });

        let mut received = 0usize;
        while let Some(chunk) = data_rx.recv().await {
            received += chunk.bytes().len();
        }
        writer.await.unwrap();
        let exit = end_rx.await.unwrap().unwrap();
        assert_eq!(exit.code, 0);
        assert_eq!(received, TOTAL_BYTES);
    }

    #[tokio::test]
    async fn slow_subscriber_with_no_deadline_times_out_without_starving_healthy() {
        let slot_sem = Arc::new(Semaphore::new(2));
        let slow_slot = Arc::new(Arc::clone(&slot_sem).acquire_owned().await.unwrap());
        let fast_slot = Arc::new(Arc::clone(&slot_sem).acquire_owned().await.unwrap());
        let (slow_tx, mut slow_rx) = mpsc::channel(1);
        let (fast_tx, mut fast_rx) = mpsc::channel(4);
        let slow_bytes = Arc::new(Semaphore::new(64));
        let fast_bytes = Arc::new(Semaphore::new(1024));

        // Fill slow subscriber's single chunk slot.
        let slow_first = PublishTarget {
            id: 1,
            data: slow_tx.clone(),
            bytes: Arc::clone(&slow_bytes),
            slot: Arc::clone(&slow_slot),
            max_output_bytes: 64,
        };
        assert!(
            publish_to_targets(
                vec![slow_first],
                None,
                Channel::Stdout,
                b"one".to_vec(),
                None
            )
            .await
            .is_empty()
        );

        // Concurrent publish with deadline=None must deliver to fast immediately
        // and fail slow with Lagged within DEFAULT_BACKPRESSURE_WAIT + slack.
        let slow_t = PublishTarget {
            id: 1,
            data: slow_tx,
            bytes: slow_bytes,
            slot: slow_slot,
            max_output_bytes: 64,
        };
        let fast_t = PublishTarget {
            id: 2,
            data: fast_tx,
            bytes: fast_bytes,
            slot: fast_slot,
            max_output_bytes: 1024,
        };
        let pub_task = tokio::spawn(publish_to_targets(
            vec![slow_t, fast_t],
            None,
            Channel::Stdout,
            b"two".to_vec(),
            None,
        ));
        let fast_chunk = tokio::time::timeout(Duration::from_millis(200), fast_rx.recv())
            .await
            .expect("healthy subscriber must not wait for stalled sibling")
            .unwrap();
        assert_eq!(fast_chunk.bytes(), b"two");
        let failed =
            tokio::time::timeout(DEFAULT_BACKPRESSURE_WAIT + Duration::from_secs(2), pub_task)
                .await
                .expect("deadline=None must never deadlock forever")
                .unwrap();
        assert_eq!(failed, vec![(1, Err(CommandError::Lagged))]);
        assert_eq!(slow_rx.recv().await.unwrap().bytes(), b"one");
    }
}
