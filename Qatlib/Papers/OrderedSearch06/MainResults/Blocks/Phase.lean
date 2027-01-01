/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Blocks.Address

@[expose] public section

/-!
# One physical comparison for the antiperiodic query at any requested endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Blocks

open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Matrix

variable {b n k : ℕ} [NeZero b]

/-- The physical comparison phase reads only the address register. -/
def oracle (b : ℕ) (o : Fin n → Bool) : Matrix (Register n b) (Register n b) ℂ :=
  PhaseOracle (fun p => paddedComparisons o p.1.val)

/-- The extra sign in the second half of Eq. (3) is independent of the target. -/
def sign (n b : ℕ) : Matrix (Register n b) (Register n b) ℂ :=
  PhaseOracle (fun p => decide (b ≤ p.2.val))

omit [NeZero b] in
/-- The addressed phase is unitary on all extended states. -/
theorem legal (o : Fin n → Bool) : oracle b o ∈ unitaryGroup (Register n b) ℂ :=
  phaseOracle_unitary _

omit [NeZero b] in
/-- The fixed sign gate is a unitary diagonal. -/
theorem sign_legal : sign n b ∈ unitaryGroup (Register n b) ℂ :=
  phaseOracle_unitary _

/-- Write and erase the address around a comparison, then supply the
oracle-independent sign of the second half. -/
theorem one (o : Fin n → Bool) (f : Fin b → ℕ) (v : QState (Fin (2*b))) :
    let p := permMatrix (attach (n := n) f)
    let q := comparisonPhase (NeZero.pos b) (fun i => paddedComparisons o (f i))
    ApplyGate (sign n b) (ApplyGate p (ApplyGate (oracle b o)
      (ApplyGate p (TensorState (Ket 0) v)))) = TensorState (Ket 0) (ApplyGate q v) := by
  intro p q
  funext r
  rcases r with ⟨j,i⟩
  simp only [sign,oracle,p,applyGate_phaseOracle,applyGate_permMatrix (involution _),
    involution f _,tensorState_apply,q,comparisonPhase,applyGate_diagonal]
  by_cases hj : j = 0
  · subst j
    simp only [attach,Equiv.swap_apply_left,clamped,signedComparison]
    by_cases h : i.val < b
    · cases paddedComparisons o (f (halfLabel (NeZero.pos b) i)) <;>
        simp [h,not_le.mpr h]
    · cases paddedComparisons o (f (halfLabel (NeZero.pos b) i)) <;>
        simp [h,not_lt.mp h]
  · simp [Ket,hj]

end Qatlib.Papers.OrderedSearch06.MainResults.Blocks
