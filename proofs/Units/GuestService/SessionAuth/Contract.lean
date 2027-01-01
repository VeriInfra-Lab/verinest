import Qedup
import Aeneas
import Extracted.SandproofGuestService.Types
import Extracted.SandproofGuestService.Funs

namespace Proofs.Units.GuestService.SessionAuth

open Aeneas Aeneas.Std Result
open Extracted.SandproofGuestService
open Extracted.SandproofGuestService.session

/-- Exact exhaustive 4-way classification of `decide_guest_activation_identity`:
verifies live MMDS metadata validity, non-template-seal, non-zero hash, and request-hash match,
then distinguishes `AcceptInitial`, `AcceptSameInstance`, `AcceptAuthorizedForkRotation`, and
`RejectUnauthenticated` (including cross-template rotation rejection). -/
@[qedup.spec id := "decide_guest_activation_identity_exhaustive", root := "sandproof_guest_service::session::decide_guest_activation_identity"]
def DecideGuestActivationIdentityExhaustive : Prop :=
  ∀ (metadata_instance_valid metadata_template_valid metadata_is_template_seal
     metadata_hash_nonzero request_matches_mmds_hash has_existing_identity
     same_instance same_template : Bool),
    let meta_ok :=
      metadata_instance_valid = true ∧
      metadata_template_valid = true ∧
      metadata_is_template_seal = false ∧
      metadata_hash_nonzero = true ∧
      request_matches_mmds_hash = true
    let r := decide_guest_activation_identity metadata_instance_valid metadata_template_valid
      metadata_is_template_seal metadata_hash_nonzero request_matches_mmds_hash
      has_existing_identity same_instance same_template
    (r = ok GuestActivationIdentityDecision.AcceptInitial ↔
      (meta_ok ∧ has_existing_identity = false)) ∧
    (r = ok GuestActivationIdentityDecision.AcceptSameInstance ↔
      (meta_ok ∧ has_existing_identity = true ∧ same_template = true ∧ same_instance = true)) ∧
    (r = ok GuestActivationIdentityDecision.AcceptAuthorizedForkRotation ↔
      (meta_ok ∧ has_existing_identity = true ∧ same_template = true ∧ same_instance = false)) ∧
    (r = ok GuestActivationIdentityDecision.RejectUnauthenticated ↔
      (¬meta_ok ∨ (has_existing_identity = true ∧ same_template = false)))

/-- Mismatched request hash, template seal metadata, zero hash, or cross-template rotation is
always rejected with `RejectUnauthenticated`. -/
@[qedup.spec id := "decide_guest_activation_identity_rejects_stale_or_template_seal", root := "sandproof_guest_service::session::decide_guest_activation_identity"]
def DecideGuestActivationIdentityRejectsStaleOrTemplateSeal : Prop :=
  ∀ (metadata_instance_valid metadata_template_valid metadata_is_template_seal
     metadata_hash_nonzero request_matches_mmds_hash has_existing_identity
     same_instance same_template : Bool),
    (request_matches_mmds_hash = false ∨
     metadata_is_template_seal = true ∨
     metadata_hash_nonzero = false ∨
     (has_existing_identity = true ∧ same_template = false)) →
    decide_guest_activation_identity metadata_instance_valid metadata_template_valid
      metadata_is_template_seal metadata_hash_nonzero request_matches_mmds_hash
      has_existing_identity same_instance same_template =
      ok GuestActivationIdentityDecision.RejectUnauthenticated

end Proofs.Units.GuestService.SessionAuth
