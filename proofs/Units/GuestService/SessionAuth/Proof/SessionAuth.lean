import Qedup
import Aeneas
import Proofs.Units.GuestService.SessionAuth.Contract

namespace Proofs.Units.GuestService.SessionAuth

open Aeneas Aeneas.Std Result
open Extracted.SandproofGuestService
open Extracted.SandproofGuestService.session

@[qedup.proof of := DecideGuestActivationIdentityExhaustive]
theorem decide_guest_activation_identity_exhaustive_ok :
    DecideGuestActivationIdentityExhaustive := by
  intro metadata_instance_valid metadata_template_valid metadata_is_template_seal
    metadata_hash_nonzero request_matches_mmds_hash has_existing_identity
    same_instance same_template
  unfold decide_guest_activation_identity
  cases metadata_instance_valid <;> cases metadata_template_valid <;>
    cases metadata_is_template_seal <;> cases metadata_hash_nonzero <;>
    cases request_matches_mmds_hash <;> cases has_existing_identity <;>
    cases same_instance <;> cases same_template <;> simp

@[qedup.proof of := DecideGuestActivationIdentityRejectsStaleOrTemplateSeal]
theorem decide_guest_activation_identity_rejects_stale_or_template_seal_ok :
    DecideGuestActivationIdentityRejectsStaleOrTemplateSeal := by
  intro metadata_instance_valid metadata_template_valid metadata_is_template_seal
    metadata_hash_nonzero request_matches_mmds_hash has_existing_identity
    same_instance same_template hBad
  have h := (decide_guest_activation_identity_exhaustive_ok metadata_instance_valid
    metadata_template_valid metadata_is_template_seal metadata_hash_nonzero
    request_matches_mmds_hash has_existing_identity same_instance same_template).2.2.2
  apply h.mpr
  rcases hBad with hReq | hSeal | hZero | hCross
  · exact Or.inl (fun hm => by simp [hReq] at hm)
  · exact Or.inl (fun hm => by simp [hSeal] at hm)
  · exact Or.inl (fun hm => by simp [hZero] at hm)
  · exact Or.inr hCross

end Proofs.Units.GuestService.SessionAuth
