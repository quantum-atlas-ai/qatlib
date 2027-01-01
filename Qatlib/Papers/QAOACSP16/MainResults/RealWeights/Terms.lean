/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Robust
public import Qatlib.Papers.QAOACSP16.MainResults.Uniform.Every
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed monomials driven by genuinely real independent weights

The deterministic multiplier is one for generalized XOR and
a negative attenuation for the product-state encoding of a Pauli
operator. It can have a different value at every label.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights

open MeasureTheory Readout Grid
open PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Fixed support geometry and a deterministic conversion factor.
Only the real weights will be sampled. -/
structure Terms (V : Type) (m : ℕ) where
  /-- Chosen set of variables in each monomial. -/
  support : Fin m → Finset V
  /-- Every support contains at least one variable. -/
  active : ∀ i, (support i).Nonempty
  /-- Signed conversion of a weight to the preparation objective. -/
  scale : Fin m → ℝ
  /-- Conversion never magnifies a perturbation of a weight. -/
  bounded : ∀ i, |scale i| ≤ 1

namespace Terms

variable {V : Type} {m N : ℕ} {B : ℝ} (A : Terms V m)

/-- True centered objective on a Boolean assignment. -/
def value (w : Fin m → ℝ) (x : V → Bool) :=
  ∑ i, A.scale i * w i * charFun (A.support i) x

/-- Rounded value, calculable solely from the integer grid record. -/
def grid (B : ℝ) (z : Fin m → Fin (N+1)) := A.value (fun i => weight B (z i))

/-- A deterministic perturbation estimate uniform over all assignments. -/
theorem perturb {w v : Fin m → ℝ} {e : ℝ} (he : ∀ i, |w i - v i| ≤ e) (x : V → Bool) :
    |A.value w x - A.value v x| ≤ m*e := by
  rw [value,value,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i) : |A.scale i * w i * charFun (A.support i) x -
      A.scale i * v i * charFun (A.support i) x| ≤ e := by
    rw [← sub_mul,← mul_sub,abs_mul,Walsh.abs_char,mul_one,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (A.bounded i)).trans (he i)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by simp)

variable (hB : 0 < B) (hN : 0 < N)

/-- Apply the deterministic estimate to every possible ideal rounding. -/
theorem grid_error (w : Fin m → Input B) (z : Fin m → Fin (N+1))
    (hz : 0 < (sample hB hN w).prob z) (x : V → Bool) :
    |A.grid B z x - A.value (fun i => (w i).val) x| ≤ m * (2*B/N) := by
  refine A.perturb (fun i => Grid.error hB hN (w i) ?_) x
  apply lt_of_le_of_ne ((law hB hN (w i)).nonneg _)
  intro he
  exact hz.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)

variable (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]

/-- Population of the encoded finite drive. -/
def drive : Drive V (Fin (N+1)) m where
  support := A.support
  active := A.active
  law i := rounded hB hN (M i)
  amplitude i j := A.scale i * weight B j

/-- The unknown input distribution never enters the realized cost. -/
theorem realized (z : Fin m → Fin (N+1)) :
    (A.drive hB hN M).cost z = A.grid B z := rfl

/-- The converted coefficient is bounded in the same interval. -/
theorem amplitude (i : Fin m) (j : Fin (N+1)) :
    |(A.drive hB hN M).amplitude i j| ≤ B := by
  rw [drive,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (A.bounded i)).trans (weight_bound hB hN _)

/-- The integrated finite drive is centered whenever the actual inputs are. -/
theorem centered (hc : ∀ i, ∫ w, w.val ∂M i = 0) : (A.drive hB hN M).centered := by
  intro i
  change (rounded hB hN (M i)).expect (fun j => A.scale i * weight B j) = 0
  rw [Greedy.Avg.mul,Grid.centered _ _ _ (hc i),mul_zero]

/-- Actual integrated second moment of the unrounded scaled coefficients. -/
def mass := ∑ i, A.scale i ^ 2 * (∫ w, w.val ^ 2 ∂M i)

/-- A lower bound on the true average variance survives the finite reduction. -/
theorem mass_le :
    A.mass M ≤ Generalized.mass (A.drive hB hN M) := by
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ (rounded hB hN (M i)).expect (fun j => (A.scale i * weight B j)^2)
  simp only [mul_pow]
  rw [Greedy.Avg.mul]
  exact mul_le_mul_of_nonneg_left (Grid.second hB hN (M i)) (sq_nonneg _)

end Terms

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights
