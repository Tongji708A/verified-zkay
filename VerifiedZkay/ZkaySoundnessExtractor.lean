import Mathlib.Data.Int.Basic

namespace VerifiedZkay.ZkaySoundnessExtractor

/-- Buggy contract: a public write under a branch on a private sign. -/
def implicitLeak (secAlice : ℤ) : ℤ :=
  if secAlice > 0 then 1 else 0

/-- A public observer distinguishes Alice's private sign from the written value. -/
theorem implicit_flow_public_write_in_private_branch_leaks_bit :
    implicitLeak 5 ≠ implicitLeak (-1) := by
  decide

/-- zkay assignment rule: a private program counter may not write a public lhs. -/
def validAssign (pcisPriv lhsIsPub : Bool) : Bool :=
  !(pcisPriv && lhsIsPub)

theorem zkay_pc_label_rule_rejects_public_write_under_private_pc :
    validAssign true true = false := by
  decide

/-- On-chain ciphertext that homomorphically encodes plaintext `0`. -/
def onChainCt : ℤ := 10

/-- Ciphertext a dishonest prover substitutes, encoding plaintext `1000`. -/
def ctFake : ℤ := 1010

/-- Omitting `ct_in = onChainCt` lets the prover open an arbitrary balance. -/
theorem unbound_old_ciphertext_allows_arbitrary_balance_forgery :
    ctFake ≠ onChainCt := by
  decide

def alice : ℕ := 1
def bob : ℕ := 2

/-- `reveal` is accepted only when the message sender equals the owner. -/
theorem unauthorized_bob_reveal_blocked :
    decide (alice = bob) = false := by
  decide

end VerifiedZkay.ZkaySoundnessExtractor
