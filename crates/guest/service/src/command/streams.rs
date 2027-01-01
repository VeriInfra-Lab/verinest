use super::{Arc, Channel, CommandError, CommandExit, CommandIdentity, ManagedCommand, Shared};
use std::time::Duration;
use tokio::sync::{OwnedSemaphorePermit, Semaphore, mpsc, oneshot, watch};
use tokio::task::JoinSet;
use tokio::time::Instant;

/// Finite backpressure wait ceiling when a command has no explicit execution
/// deadline (`deadline: None`), preventing unbounded stalls on deadlocked readers.
const DEFAULT_BACKPRESSURE_WAIT: Duration = Duration::from_secs(2);

/// Per-chunk backpressure ceiling for lagging secondary `Connect` subscribers
/// when multiple subscribers are attached (`targets.len() > 1`), ensuring a
/// stalled observer is evicted without blocking the healthy primary `Start` stream.
const SECONDARY_BACKPRESSURE_WAIT: Duration = Duration::from_secs(2);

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
    is_primary: bool,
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
    is_primary: bool,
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
                is_primary: subscriber.is_primary,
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
    let cancelled = Some(shared.output_wait_cancelled.subscribe());
    let failed =
        publish_to_targets(targets, Some(shared), cancelled, channel, bytes, deadline).await;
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
    mut cancelled: Option<watch::Receiver<bool>>,
    channel: Channel,
    full: Arc<[u8]>,
    deadline: Option<Instant>,
    bound_secondary_wait: bool,
) -> Option<(u64, Result<CommandExit, CommandError>)> {
    if target.max_output_bytes == 0 {
        return None;
    }
    let mut offset = 0;
    while offset < full.len() || (full.is_empty() && offset == 0) {
        let chunk_deadline = if bound_secondary_wait {
            let cap = Instant::now().checked_add(SECONDARY_BACKPRESSURE_WAIT);
            match (deadline, cap) {
                (Some(d), Some(c)) => Some(d.min(c)),
                (Some(d), None) => Some(d),
                (None, c) => c,
            }
        } else {
            deadline.or_else(|| Instant::now().checked_add(DEFAULT_BACKPRESSURE_WAIT))
        };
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
            cancelled.as_mut(),
            channel,
            chunk,
            count,
            chunk_deadline,
        )
        .await
        {
            Ok(()) => {}
            Err(SendOutcome::Cancelled) => {
                // Signal/deadline cancellation immediately aborts backpressure
                // waits so the driver reaps the killed child without hanging.
                return None;
            }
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
    cancelled: Option<watch::Receiver<bool>>,
    channel: Channel,
    bytes: Vec<u8>,
    deadline: Option<Instant>,
) -> Vec<(u64, Result<CommandExit, CommandError>)> {
    let full: Arc<[u8]> = bytes.into();
    if targets.len() == 1 {
        let target = targets.pop().expect("len == 1");
        return publish_single_target(
            target,
            shared.map(Arc::clone),
            cancelled,
            channel,
            full,
            deadline,
            false,
        )
        .await
        .into_iter()
        .collect();
    }
    let mut set = JoinSet::new();
    for target in targets {
        let shared = shared.map(Arc::clone);
        let cancelled = cancelled.clone();
        let full = Arc::clone(&full);
        let bound_secondary = !target.is_primary;
        set.spawn(publish_single_target(
            target,
            shared,
            cancelled,
            channel,
            full,
            deadline,
            bound_secondary,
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
    Cancelled,
}

async fn wait_for_cancellation(cancelled: Option<&mut watch::Receiver<bool>>) {
    match cancelled {
        Some(rx) => {
            if *rx.borrow_and_update() {
                return;
            }
            while rx.changed().await.is_ok() {
                if *rx.borrow_and_update() {
                    return;
                }
            }
            std::future::pending::<()>().await;
        }
        None => std::future::pending().await,
    }
}

async fn wait_for_deadline(deadline: Option<Instant>) {
    match deadline {
        Some(at) => tokio::time::sleep_until(at).await,
        None => std::future::pending().await,
    }
}

async fn wait_and_send(
    target: &PublishTarget,
    shared: Option<&Arc<Shared>>,
    mut cancelled: Option<&mut watch::Receiver<bool>>,
    channel: Channel,
    chunk: Arc<[u8]>,
    count: u32,
    deadline: Option<Instant>,
) -> Result<(), SendOutcome> {
    // Deliver immediately whenever the subscriber has capacity, even after
    // `output_wait_cancelled` (e.g. a child ignoring SIGTERM keeps producing
    // output for an active reader until main exit). Only blocking backpressure
    // waits are aborted by cancellation.
    let permit = match Arc::clone(&target.bytes).try_acquire_many_owned(count) {
        Ok(permit) => Some(permit),
        Err(tokio::sync::TryAcquireError::Closed) => return Err(SendOutcome::Closed),
        Err(tokio::sync::TryAcquireError::NoPermits) => None,
    };
    if let Some(permit) = permit {
        let output = CommandOutput {
            channel,
            bytes: chunk,
            _bytes: permit,
            _subscriber: Arc::clone(&target.slot),
            _record: shared.map(Arc::clone),
        };
        return match target.data.try_send(output) {
            Ok(()) => Ok(()),
            Err(mpsc::error::TrySendError::Closed(_)) => Err(SendOutcome::Closed),
            Err(mpsc::error::TrySendError::Full(output)) => {
                if cancelled.as_mut().is_some_and(|rx| *rx.borrow_and_update()) {
                    return Err(SendOutcome::Cancelled);
                }
                let sleep_deadline = wait_for_deadline(deadline);
                tokio::pin!(sleep_deadline);
                let wait_cancelled = wait_for_cancellation(cancelled);
                tokio::pin!(wait_cancelled);
                tokio::select! {
                    biased;
                    () = &mut wait_cancelled => Err(SendOutcome::Cancelled),
                    () = &mut sleep_deadline => Err(SendOutcome::TimedOut),
                    res = target.data.send(output) => res.map_err(|_| SendOutcome::Closed),
                }
            }
        };
    }

    if cancelled.as_mut().is_some_and(|rx| *rx.borrow_and_update()) {
        return Err(SendOutcome::Cancelled);
    }
    let sleep_deadline = wait_for_deadline(deadline);
    tokio::pin!(sleep_deadline);
    let wait_cancelled = wait_for_cancellation(cancelled);
    tokio::pin!(wait_cancelled);
    let permit = tokio::select! {
        biased;
        () = &mut wait_cancelled => return Err(SendOutcome::Cancelled),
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
        () = &mut wait_cancelled => Err(SendOutcome::Cancelled),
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
        let is_primary = id == 0;
        streams.next_id = streams.next_id.wrapping_add(1);
        let mut subscriber = Subscriber {
            id,
            is_primary,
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
            assert!(crate::command::DEFAULT_OUTPUT_BUFFER_BYTES >= 1024 * 1024);
        }

        let slot_sem = Arc::new(Semaphore::new(1));
        let slot = Arc::new(slot_sem.acquire_owned().await.unwrap());
        let (data_tx, mut data_rx) = mpsc::channel(4);
        let (end_tx, end_rx) = oneshot::channel::<Result<CommandExit, CommandError>>();
        let bytes_sem = Arc::new(Semaphore::new(BUF_BYTES));
        let target_template = PublishTarget {
            id: 0,
            is_primary: true,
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
                    is_primary: target_template.is_primary,
                    data: target_template.data.clone(),
                    bytes: Arc::clone(&target_template.bytes),
                    slot: Arc::clone(&target_template.slot),
                    max_output_bytes: target_template.max_output_bytes,
                };
                let failed = publish_to_targets(
                    vec![target],
                    None,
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
            is_primary: false,
            data: slow_tx.clone(),
            bytes: Arc::clone(&slow_bytes),
            slot: Arc::clone(&slow_slot),
            max_output_bytes: 64,
        };
        assert!(
            publish_to_targets(
                vec![slow_first],
                None,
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
            is_primary: false,
            data: slow_tx,
            bytes: slow_bytes,
            slot: slow_slot,
            max_output_bytes: 64,
        };
        let fast_t = PublishTarget {
            id: 0,
            is_primary: true,
            data: fast_tx,
            bytes: fast_bytes,
            slot: fast_slot,
            max_output_bytes: 1024,
        };
        let pub_task = tokio::spawn(publish_to_targets(
            vec![slow_t, fast_t],
            None,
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

    #[tokio::test]
    async fn output_wait_cancelled_interrupts_long_deadline_backpressure_immediately() {
        let slot_sem = Arc::new(Semaphore::new(1));
        let slot = Arc::new(slot_sem.acquire_owned().await.unwrap());
        let (tx, _rx) = mpsc::channel(1);
        let bytes = Arc::new(Semaphore::new(16));
        let (cancel_tx, cancel_rx) = watch::channel(false);

        // Fill the single slot so the next publish blocks in backpressure.
        assert!(
            publish_to_targets(
                vec![PublishTarget {
                    id: 0,
                    is_primary: true,
                    data: tx.clone(),
                    bytes: Arc::clone(&bytes),
                    slot: Arc::clone(&slot),
                    max_output_bytes: 16,
                }],
                None,
                Some(cancel_rx.clone()),
                Channel::Stdout,
                b"0123456789abcdef".to_vec(),
                Some(Instant::now() + Duration::from_hours(1)),
            )
            .await
            .is_empty()
        );

        let started = Instant::now();
        let pub_task = tokio::spawn(publish_to_targets(
            vec![PublishTarget {
                id: 0,
                is_primary: true,
                data: tx,
                bytes,
                slot,
                max_output_bytes: 16,
            }],
            None,
            Some(cancel_rx),
            Channel::Stdout,
            b"blocked-chunk".to_vec(),
            Some(Instant::now() + Duration::from_hours(1)),
        ));
        tokio::time::sleep(Duration::from_millis(20)).await;
        cancel_tx.send_replace(true);
        let failed = tokio::time::timeout(Duration::from_millis(500), pub_task)
            .await
            .expect("SIGKILL cancellation must interrupt 3600s backpressure wait immediately")
            .unwrap();
        assert!(failed.is_empty());
        assert!(started.elapsed() < Duration::from_millis(500));
    }

    #[tokio::test]
    async fn output_wait_cancelled_still_delivers_non_blocking_output_for_ignored_sigterm() {
        let slot_sem = Arc::new(Semaphore::new(1));
        let slot = Arc::new(slot_sem.acquire_owned().await.unwrap());
        let (tx, mut rx) = mpsc::channel(4);
        let bytes = Arc::new(Semaphore::new(1024));
        let (_cancel_tx, cancel_rx) = watch::channel(true);

        let failed = publish_to_targets(
            vec![PublishTarget {
                id: 0,
                is_primary: true,
                data: tx,
                bytes,
                slot,
                max_output_bytes: 1024,
            }],
            None,
            Some(cancel_rx),
            Channel::Stdout,
            b"after".to_vec(),
            Some(Instant::now() + Duration::from_secs(30)),
        )
        .await;
        assert!(failed.is_empty());
        assert_eq!(rx.recv().await.unwrap().bytes(), b"after");
    }

    #[tokio::test]
    async fn lagging_secondary_connect_is_evicted_within_2s_even_with_3600s_deadline() {
        let slot_sem = Arc::new(Semaphore::new(2));
        let primary_slot = Arc::new(Arc::clone(&slot_sem).acquire_owned().await.unwrap());
        let secondary_slot = Arc::new(Arc::clone(&slot_sem).acquire_owned().await.unwrap());
        let (primary_tx, mut primary_rx) = mpsc::channel(4);
        let (secondary_tx, _secondary_rx) = mpsc::channel(1);
        let primary_bytes = Arc::new(Semaphore::new(1024));
        let secondary_bytes = Arc::new(Semaphore::new(16));

        // Saturate secondary's single slot.
        assert!(
            publish_to_targets(
                vec![PublishTarget {
                    id: 1,
                    is_primary: false,
                    data: secondary_tx.clone(),
                    bytes: Arc::clone(&secondary_bytes),
                    slot: Arc::clone(&secondary_slot),
                    max_output_bytes: 16,
                }],
                None,
                None,
                Channel::Stdout,
                b"0123456789abcdef".to_vec(),
                Some(Instant::now() + Duration::from_hours(1)),
            )
            .await
            .is_empty()
        );

        let pub_task = tokio::spawn(publish_to_targets(
            vec![
                PublishTarget {
                    id: 0,
                    is_primary: true,
                    data: primary_tx,
                    bytes: primary_bytes,
                    slot: primary_slot,
                    max_output_bytes: 1024,
                },
                PublishTarget {
                    id: 1,
                    is_primary: false,
                    data: secondary_tx,
                    bytes: secondary_bytes,
                    slot: secondary_slot,
                    max_output_bytes: 16,
                },
            ],
            None,
            None,
            Channel::Stdout,
            b"healthy-data".to_vec(),
            Some(Instant::now() + Duration::from_hours(1)),
        ));
        let chunk = tokio::time::timeout(Duration::from_millis(200), primary_rx.recv())
            .await
            .expect("healthy primary must receive immediately")
            .unwrap();
        assert_eq!(chunk.bytes(), b"healthy-data");
        let failed = tokio::time::timeout(
            SECONDARY_BACKPRESSURE_WAIT + Duration::from_secs(2),
            pub_task,
        )
        .await
        .expect("secondary Connect must be evicted within 2s, not 3600s")
        .unwrap();
        assert_eq!(failed, vec![(1, Err(CommandError::Lagged))]);
    }
}
