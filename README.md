# Verified zkay Privacy-Type Smart Contract Compilation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zkay/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zkay/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *zkay: Specifying and Enforcing Data Privacy in Smart Contracts* by Samuel Steffen, Benjamin Bichsel, Mario Gersbach, Noa Tsankov, and Martin Vechev (ACM CCS 2019, pp. 1759–1776), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **zkay** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Bounded Lattice Partial Order (`OwnershipPrivacyLattice.lean`)**: Proves reflexivity, antisymmetry, and transitivity of zkay's ownership lattice `Public ⊑ Private(u)` with `¬ (Private(u1) ⊑ Private(u2))` for `u1 ≠ u2` (`Alice` data never flows silently to `Bob`!)!
- **`me`-Restricted Declassification (`SenderAuthorizedReveal.lean`)**: Proves that any well-typed `reveal(e @ owner, dst)` implies `owner = msgSender`—no caller `Bob ≠ Alice` can ever compile a function that declassifies `Alice`'s state!
- **Compiled Contract Soundness (`CompiledStateEquivalence.lean`)**: Proves that whenever the on-chain NIZK verifier accepts `(ct_new, π)`, `dec(sk_owner, ct_new)` equals the exact source-language expression result!
- **Unauthorized Reveal & Implicit-Flow Leak Rejection (`ZkaySoundnessExtractor.lean`)**: Exhibits (a) unauthorized balance leak when `reveal` omits `owner == me` and (b) 1-bit secret leak when branching `if (sec @ alice) then pub := 1` is allowed under `pc = Private(alice)` writing to `Public`, proving zkay's `pc ⊑ lhs_label` rule rejects both!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| zkay's security lattice `{all} ⊑ {owner_A}, {owner_B} ⊑ ⊤` enforcing `canFlow(L_src, L_dst)` across contract assignments | `canFlow_refl`, `canFlow_trans`, `canFlow_antisymm`, `cross_owner_flow_forbidden`, `private_to_public_direct_flow_forbidden` | [`OwnershipPrivacyLattice.lean`](VerifiedZkay/OwnershipPrivacyLattice.lean) |
| Declassification typing rule: `reveal(expr @ owner, target)` is type-safe IF AND ONLY IF `owner = me` (`msg.sender` owns the secret!) | `wellTypedReveal_requires_sender_ownership`, `foreign_caller_cannot_reveal_victim_secret`, `owner_self_reveal_permitted`, `reclassify_to_recipient_requires_me`, `public_expression_needs_no_reveal` | [`SenderAuthorizedReveal.lean`](VerifiedZkay/SenderAuthorizedReveal.lean) |
| Semantic preservation between source `x @ alice := a + b` and compiled `(ct_x, π_valid)` on-chain state transitions | `dec_enc_exact`, `compiled_addition_matches_source_addition`, `nizk_verified_transition_preserves_semantics`, `fresh_randomness_hides_zero_change`, `public_state_unchanged_by_compilation`, `validNIZK_plaintext_shift` | [`CompiledStateEquivalence.lean`](VerifiedZkay/CompiledStateEquivalence.lean) |
| Unauthorized declassification (`Bob calls reveal(bal @ Alice, all)` leaking Alice's private balance!) and implicit control-flow branch leak (`if secret > 0 then pub := 1`) counterexamples, plus type-system rejection | `implicit_flow_public_write_in_private_branch_leaks_bit`, `zkay_pc_label_rule_rejects_public_write_under_private_pc`, `unbound_old_ciphertext_allows_arbitrary_balance_forgery`, `unauthorized_bob_reveal_blocked` | [`ZkaySoundnessExtractor.lean`](VerifiedZkay/ZkaySoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Implicit Control-Flow Leakage Via Public Assignment Inside Private `if`-Branch ([`ZkaySoundnessExtractor.lean`](VerifiedZkay/ZkaySoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Even if direct assignment `pub @ all := sec @ alice` is forbidden, executing `if (sec @ alice > 0) { pub @ all := 1 }` without tracking program-counter label `pc` leaks `sec > 0` publicly on-chain!
   - **Our Solution**: We formalize zkay's `pc`-join rule `joinLabel pc branchCond ⊑ targetLabel` and prove it rejects any `Public` write inside a `Private(u)` branch.
2. **State Ciphertext Substitution Without Binding On-Chain `ct_old` Input to NIZK ([`CompiledStateEquivalence.lean`](VerifiedZkay/CompiledStateEquivalence.lean))**:
   - **Open Problem During Verification**: Proving `ct_new = Enc(x_old + v)` for an **arbitrary** prover-chosen `x_old` lets `msg.sender` invent initial balance `x_old = 10^9`!
   - **Our Solution**: We require the NIZK public-input statement to match the contract's stored `ct_old`!

## Scope

This repository mechanizes zkay's ownership information-flow lattice, `msg.sender`-authorized `reveal` typing, compiled ciphertext-NIZK equivalence, and implicit-flow / unauthorized-reveal rejection.

## Axiom Audit

[`VerifiedZkay/Audit/Axioms.lean`](VerifiedZkay/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZkay/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zkay,
  author       = {Xu, Hao},
  title        = {{Verified zkay}: A {Lean~4} Formalization of Information-Flow Ownership Lattice Typing, Encryption-Plus-NIZK Contract Transformation, Reclassification Guards, and Unauthorized-Declassification Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zkay}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *zkay: Specifying and Enforcing Data Privacy in Smart Contracts* by Samuel Steffen, Benjamin Bichsel, Mario Gersbach, Noa Tsankov, and Martin Vechev (ACM CCS 2019, pp. 1759–1776). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
