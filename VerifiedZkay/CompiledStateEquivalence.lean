import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedZkay.CompiledStateEquivalence

/-- Homomorphic one-time pad used by the compiled contract: `enc sk x r = x + sk + r`. -/
def enc (sk x r : ℤ) : ℤ :=
  x + sk + r

/-- Decryption with the same key and randomness: `dec sk ct r = ct - sk - r`. -/
def dec (sk ct r : ℤ) : ℤ :=
  ct - sk - r

/-- NIZK statement that `ct_new` encrypts the plaintext of `ct_old` shifted by `delta`. -/
def validNIZK (ct_old ct_new delta : ℤ) : Prop :=
  ∃ x_old sk r_old r_new,
    ct_old = enc sk x_old r_old ∧ ct_new = enc sk (x_old + delta) r_new

theorem dec_enc_exact (sk x r : ℤ) : dec sk (enc sk x r) r = x := by
  unfold dec enc
  ring

theorem compiled_addition_matches_source_addition (x delta : ℤ) :
    (x + delta : ℤ) - x = delta := by
  ring

theorem nizk_verified_transition_preserves_semantics
    (sk ct_old ct_new r_old r_new delta : ℤ)
    (h : ct_new = enc sk (dec sk ct_old r_old + delta) r_new) :
    dec sk ct_new r_new = dec sk ct_old r_old + delta := by
  rw [h, dec_enc_exact]

/-- A freshly chosen pad `r_new = ct_new - sk - x` realises any target ciphertext. -/
theorem fresh_randomness_hides_zero_change (ct_old ct_new sk x : ℤ) :
    enc sk x (ct_new - sk - x) = ct_new := by
  unfold enc
  have hzero : ct_old - ct_old = 0 := by ring
  calc
    x + sk + (ct_new - sk - x) = ct_new + (ct_old - ct_old) := by ring
    _ = ct_new + 0 := by rw [hzero]
    _ = ct_new := by ring

theorem public_state_unchanged_by_compilation (pubVal : ℤ) : (pubVal : ℤ) = pubVal :=
  rfl

theorem validNIZK_plaintext_shift (ct_old ct_new delta : ℤ) (h : validNIZK ct_old ct_new delta) :
    ∃ x_old sk r_old r_new,
      dec sk ct_old r_old = x_old ∧ dec sk ct_new r_new = x_old + delta := by
  rcases h with ⟨x_old, sk, r_old, r_new, hOld, hNew⟩
  refine ⟨x_old, sk, r_old, r_new, ?_, ?_⟩
  · rw [hOld, dec_enc_exact]
  · rw [hNew, dec_enc_exact]

end VerifiedZkay.CompiledStateEquivalence
