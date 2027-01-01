/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.FixedBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local sine and cosine errors for the marked and unmarked factors

The coefficient multiplying the marked phase comes from the same
sample. Centering removes the zeroth-order cosine contribution there
and the first-order sine contribution at each unmarked coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Estimate Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m : ℕ} {A : Drive V P m} {γ : ℝ}

/-- A uniform absolute error bound passes to the mean. -/
theorem bound {X : Type} [Fintype X] (L : FinDist X) {f : X → ℝ} {B : ℝ}
    (h : ∀ x, |f x| ≤ B) : |L.expect f| ≤ B := by
  rw [abs_le]
  exact ⟨(Avg.constant L _).symm.le.trans (Avg.mono L fun x => (abs_le.mp (h x)).1),
    (Avg.mono L fun x => (abs_le.mp (h x)).2).trans_eq (Avg.constant L _)⟩

variable (ha : A.bounded) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
include ha hγ

/-- Magnitude of an individual angle. -/
theorem small (i : Fin m) (p : P) : |turn A γ i p| ≤ γ := by
  rw [turn,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
  linarith only [mul_le_mul_of_nonneg_left (ha i p) hγ]

/-- The sine with an extra marked coefficient is of order γ. -/
theorem marked_sine (i : Fin m) : |localSin A γ i (A.amplitude i)| ≤ γ := by
  apply bound
  intro p
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((ha i p).trans (by norm_num))).trans
    (Real.abs_sin_le_abs.trans (small ha hγ i p))

variable (hc : A.centered)
include hc

/-- The weighted cosine on the marked coordinate has no constant term. -/
theorem marked_cosine (i : Fin m) : |localCos A γ i (A.amplitude i)| ≤ γ^2 := by
  rw [localCos,← sub_zero ((A.law i).expect _),← hc i,← Avg.sub]
  apply bound
  intro p
  rw [← mul_sub_one,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((ha i p).trans (by norm_num))).trans ?_
  have ht : turn A γ i p ^ 2 ≤ γ^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (small ha hγ i p) _)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  linarith only [ht,Real.one_sub_sq_div_two_le_cos (x := turn A γ i p),sq_nonneg γ]

include hγ'

/-- The ordinary sine factor is cubic because its linear term cancels. -/
theorem ordinary (i : Fin m) : |localSin A γ i (fun _ => 1)| ≤ γ^3 := by
  have ht : (A.law i).expect (turn A γ i) = 0 := by
    unfold turn
    rw [Avg.mul,hc i,mul_zero]
  simp only [localSin,one_mul]
  rw [← sub_zero ((A.law i).expect _),← ht,← Avg.sub]
  exact bound _ fun p => (sine_error ((small ha hγ i p).trans hγ')).trans
    (pow_le_pow_left₀ (abs_nonneg _) (small ha hγ i p) _)

omit hc in
/-- The marked sine retains the exact linear coefficient. -/
theorem linear (i : Fin m) :
    |localSin A γ i (A.amplitude i) - 2*γ*A.second i| ≤ γ^3 := by
  rw [localSin,Drive.second,← Avg.mul,← Avg.sub]
  apply bound
  intro p
  rw [show A.amplitude i p * Real.sin (turn A γ i p) - 2*γ*A.amplitude i p ^ 2 =
    A.amplitude i p * (Real.sin (turn A γ i p) - turn A γ i p) by rw [turn];ring,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((ha i p).trans (by norm_num))).trans ?_
  exact (sine_error ((small ha hγ i p).trans hγ')).trans
    (pow_le_pow_left₀ (abs_nonneg _) (small ha hγ i p) _)

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
