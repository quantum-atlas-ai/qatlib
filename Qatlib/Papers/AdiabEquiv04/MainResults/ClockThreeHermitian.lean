/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeTerms

@[expose] public section

/-!
# Hermitian propagation terms on the actual clock wires

The forward and reverse transition printed in §3.2.1 are an adjoint
pair on the same support. They jointly give a Hermitian three-local term
in the sense of §2.1.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The sum of two terms on the same wires remains on those wires. -/
private theorem same_support_add {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A B : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (ha : ClockWireLocal S T A) (hb : ClockWireLocal S T B) : ClockWireLocal S T (A + B) := by
  constructor
  · intro x y h
    simp only [Matrix.add_apply, ha.zeroOutside x y h, hb.zeroOutside x y h, add_zero]
  · intro x y x' y' h h' hx hy
    simp only [Matrix.add_apply, ha.entryEq x y x' y' h h' hx hy, hb.entryEq x y x' y' h h' hx hy]

/-- The two diagonals and the paired transition in §3.2.1 are exact
Hermitian terms on at most three wires each. -/
theorem source_three_hermitian_step {n L : ℕ} (hL : 2 ≤ L) (g : TwoQubitGate n) (l : Fin L) :
    let P := basisProj (liftClock n L (prevPattern n L hL l))
    let Q := basisProj (liftClock n L (nextPattern n L hL l))
    let F := sourceForwardThree (gateMatrix g) l
    let R := -(F + Fᴴ)
    P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      ClockWireLocal ∅ (propagationClockWires l) P ∧
      ClockWireLocal ∅ (propagationClockWires l) Q ∧
      ClockWireLocal {g.i, g.j} {l} R ∧
      (propagationClockWires l).card ≤ 3 ∧ ({g.i, g.j} : Finset (Fin n)).card + 1 ≤ 3 ∧
      P + Q + R = (sourcePropThree hL (gateMatrix g) l).mat := by
  intro P Q F R
  have hF : ClockWireLocal {g.i, g.j} {l} F := source_three_forward_local g l
  have hR : ClockWireLocal {g.i, g.j} {l} R := by
    simpa only [R, neg_one_smul] using (same_support_add hF hF.adjoint).scale (-1)
  have hDiag := source_three_diagonals_local (n := n) hL l
  refine ⟨basisProj_isHermitian _, basisProj_isHermitian _,
    (isHermitian_add_transpose_self F).neg, hDiag.1, hDiag.2, hR,
    Finset.card_le_three, Nat.add_le_add_right Finset.card_le_two 1, ?_⟩
  change P + Q + -(F + Fᴴ) = P + Q - F - Fᴴ
  abel

end Qatlib.Papers.AdiabEquiv04.MainResults
