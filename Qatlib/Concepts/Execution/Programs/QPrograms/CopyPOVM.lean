/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.EffectProducts
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.CopyRegisters

@[expose] public section

/-!
# Independent copies for a sequence of finite readouts

Combine a measurement on the first copies with a classically
selected measurement on the remaining copies. The input index
records the number of physical copies. A batch may use different
measurements, including a different decoder at each position.

## Main statements

* `weight_follow` computes the joint probability on a common input.
* `weight_batch` identifies all outcomes of an indexed batch.
* `weight_single` transfers a program using one copy to this interface.

The product-state convention is as in [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

noncomputable section
open Matrix
open scoped Classical Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
open Qatlib.Concepts.ProgramKit.Effects
namespace Qatlib.Concepts.ProgramKit.CopyPOVM

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {k r : ℕ}

/-- Name the only basis index of a single-copy input register. -/
def one (I : Type*) : Copies I 1 ≃ I where
  toFun v := v 0
  invFun i := fun _ => i
  left_inv v := funext fun i => congrArg v (Subsingleton.elim _ i)
  right_inv _ := rfl

/-- Use a measurement on the one-copy register. -/
def single (P : POVM X I) := pull (one I) P

/-- The one-copy identification preserves the full input probability. -/
theorem weight_single (P : POVM X I) (v : QState I) (x : X) :
    weight (single P) (copies v 1) x = weight P v x := by
  rw [single, weight_pull]
  have h : copies v 1 ∘ (one I).symm = v := by
    funext i
    simp [copies, one]
  rw [h]

/-- Run a measurement on k copies, then one on r more copies.
The latter is chosen from the recorded first outcome. -/
def follow (P : POVM X (Copies I k)) (next : X → POVM Y (Copies I r)) :
    POVM (X × Y) (Copies I (k+r)) :=
  pull (splitCopies I k r) (conditional P next)

/-- Every joint outcome of a two-stage measurement has the expected
conditional weight, including a block with no copies. -/
theorem weight_follow (P : POVM X (Copies I k)) (next : X → POVM Y (Copies I r))
    (v : QState I) (x : X) (y : Y) :
    weight (follow P next) (copies v (k+r)) (x, y) =
      weight P (copies v k) x * weight (next x) (copies v r) y := by
  rw [follow, weight_pull]
  have h : copies v (k+r) ∘ (splitCopies I k r).symm = TensorState (copies v k) (copies v r) := by
    funext i
    rw [Function.comp_apply, copies_split, Equiv.apply_symm_apply]
    rfl
  rw [h, weight_conditional]

/-- The initial readout on no copies returns the unique empty record. -/
def noCopies (X I : Type*) [Fintype X] [Fintype I] [DecidableEq I] :
    POVM (Fin 0 → X) (Copies I 0) :=
  assemble (fun _ => 1) (fun _ => Matrix.PosSemidef.one) (by simp)

/-- Append one measurement to a batch, returning results in the same
order as the copy blocks. -/
def append (P : POVM (Fin k → X) (Copies I (r*k))) (R : POVM X (Copies I r)) :
    POVM (Fin (k+1) → X) (Copies I (r*(k+1))) :=
  relabel ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => X))) (follow P (fun _ => R))

/-- Measure m fresh blocks of r copies each, with an indexed choice
of measurement compiled before the batch starts. -/
def batch : (m : ℕ) → (Fin m → POVM X (Copies I r)) → POVM (Fin m → X) (Copies I (r*m))
  | 0, _ => noCopies X I
  | m+1, p => append (batch m (fun i => p i.castSucc)) (p (Fin.last m))

/-- All output strings have the independent product weight, established
by tracing the POVM on the full tensor input. -/
theorem weight_batch (m : ℕ) (P : Fin m → POVM X (Copies I r))
    (v : QState I) (x : Fin m → X) :
    weight (batch m P) (copies v (r*m)) x = ∏ i, weight (P i) (copies v r) (x i) := by
  induction m with
  | zero =>
    rw [batch, Fin.prod_univ_zero]
    change (1 * vecMulVec (copies v 0) (star (copies v 0))).trace = (1 : ℂ)
    simp [trace, vecMulVec_apply, copies]
  | succ m ih =>
    rw [batch, append, weight_relabel]
    change weight (follow (batch m (fun i => P i.castSucc)) (fun _ => P (Fin.last m)))
      (copies v (r*m+r)) (fun i => x i.castSucc, x (Fin.last m)) = _
    rw [weight_follow, ih, Fin.prod_univ_castSucc]

end Qatlib.Concepts.ProgramKit.CopyPOVM
