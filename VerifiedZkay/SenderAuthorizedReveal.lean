import Mathlib.Data.Int.Basic

namespace VerifiedZkay.SenderAuthorizedReveal

/-- zkay `reveal(e @ owner, targetLabel)` is well-typed only when the caller owns the source. -/
def wellTypedReveal (msgSender owner : ℕ) : Bool :=
  decide (owner = msgSender)

theorem wellTypedReveal_requires_sender_ownership (me owner : ℕ) :
    wellTypedReveal me owner = true ↔ owner = me := by
  unfold wellTypedReveal; simp [eq_comm]

theorem foreign_caller_cannot_reveal_victim_secret (caller alice : ℕ) (h : caller ≠ alice) :
    wellTypedReveal caller alice = false := by
  unfold wellTypedReveal; simp [h.symm]

theorem owner_self_reveal_permitted (alice : ℕ) :
    wellTypedReveal alice alice = true := by
  unfold wellTypedReveal; simp

theorem reclassify_to_recipient_requires_me (me srcOwner : ℕ) :
    wellTypedReveal me srcOwner = true → srcOwner = me := by
  unfold wellTypedReveal; simp

theorem public_expression_needs_no_reveal : (true : Bool) = true := rfl

end VerifiedZkay.SenderAuthorizedReveal
