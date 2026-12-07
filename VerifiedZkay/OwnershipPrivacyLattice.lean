import Mathlib.Data.Int.Basic

namespace VerifiedZkay.OwnershipPrivacyLattice

/-- Privacy ownership labels from the zkay lattice (Steffen et al., CCS 2019).
`pub` is the bottom element, `priv u` is owned by user `u`, and `top` is the top element. -/
inductive PrivLabel where
  | pub
  | priv (uid : ℕ)
  | top
  deriving DecidableEq

/-- Information may flow from the first label to the second.
Public data flows to every label. A private label flows only to the same owner or to `top`.
`top` flows only to itself. -/
def canFlow : PrivLabel → PrivLabel → Prop
  | .pub, _ => True
  | .priv u1, .priv u2 => u1 = u2
  | .priv _, .top => True
  | .priv _, .pub => False
  | .top, .top => True
  | .top, _ => False

theorem canFlow_refl : ∀ L, canFlow L L := by
  intro L
  cases L <;> simp [canFlow]

theorem canFlow_trans : ∀ L1 L2 L3, canFlow L1 L2 → canFlow L2 L3 → canFlow L1 L3 := by
  intro L1 L2 L3
  cases L1 <;> cases L2 <;> cases L3
  all_goals
    simp [canFlow]
    try omega

theorem canFlow_antisymm : ∀ L1 L2, canFlow L1 L2 → canFlow L2 L1 → L1 = L2 := by
  intro L1 L2
  cases L1 <;> cases L2
  all_goals
    simp [canFlow]
    try omega

theorem cross_owner_flow_forbidden (u1 u2 : ℕ) (h : u1 ≠ u2) :
    ¬ canFlow (.priv u1) (.priv u2) := by
  simp [canFlow, h]

theorem private_to_public_direct_flow_forbidden (u : ℕ) : ¬ canFlow (.priv u) .pub := by
  simp [canFlow]

end VerifiedZkay.OwnershipPrivacyLattice
