/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Objective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Degree and integer heights of the compiled tables

At fixed occurrence the two finite dictionaries are independent of both
the number of equations and the number of input variables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Polynomial.Chebyshev Selection Incidence

variable {n D : ℕ} {A : E3Instance n}

/-- Magnitude of the largest coefficient, including the zero polynomial. -/
def height (p : ℤ[X]) : ℕ := p.support.sup fun i => (p.coeff i).natAbs

/-- Every coefficient fits in the stated height. -/
theorem coeff_le (p : ℤ[X]) (i : ℕ) : |p.coeff i| ≤ (height p : ℤ) := by
  by_cases h : p.coeff i = 0
  · simp [h]
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Finset.le_sup (f := fun i => (p.coeff i).natAbs)
    (Polynomial.mem_support_iff.mpr h))

/-- Finite dictionary size bound depending only on D and the fixed rule. -/
def price (D : ℕ) (f : ℤ → ℤ[X]) : ℕ :=
  (Finset.Icc (-(3 * (D : ℤ) + 1)) (3 * (D : ℤ) + 1)).sup (fun i => height (f i))

/-- Uniform bound on a single compiled coefficient. -/
theorem price_bound (f : ℤ → ℤ[X]) {i : ℤ} (hi : i.natAbs ≤ 3 * D + 1) (k : ℕ) :
    |(f i).coeff k| ≤ (price D f : ℤ) := by
  refine (coeff_le _ _).trans (Int.ofNat_le.mpr ?_)
  exact Finset.le_sup (f := fun i => height (f i)) (Finset.mem_Icc.mpr (by omega))

/-- The common integer denominator costs only a factor depending on D. -/
theorem table_coeff (hb : A.BoundedOccurrence D) (f : ℤ → ℤ[X]) (k : ℕ) :
    |(table D A f).coeff k| ≤ (A.numEquations : ℤ) * (rows D * (price D f : ℤ)) := by
  rw [table, finsetSum_coeff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (p : Triple n) (hp : p ∈ presentTriples A) :
      |(C (copies D A p : ℤ) *
        ∑ x : Row A p, C (mark x) * f (localFreq x)).coeff k| ≤ rows D * (price D f : ℤ) := by
    rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), finsetSum_coeff,
      ← copies_card hb hp, Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (Int.natCast_nonneg _)
    calc
      _ ≤ ∑ _ : Row A p, (price D f : ℤ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [coeff_C_mul, abs_mul, mark_abs hp, one_mul, freq_eq hp]
        exact price_bound f (frequency_bound hp hb _) _
      _ = _ := by simp
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_rfl

/-- Local frequency support gives a degree cap for any table. -/
theorem table_degree (hb : A.BoundedOccurrence D) (f : ℤ → ℤ[X])
    (h : ∀ j, (f j).natDegree ≤ j.natAbs) :
    (table D A f).natDegree ≤ 3 * D + 1 := by
  unfold table
  apply natDegree_sum_le_of_forall_le
  intro p hp
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro x _
  rw [freq_eq hp]
  exact (natDegree_C_mul_le _ _).trans ((h _).trans (frequency_bound hp hb _))

/-- Degree of the critical polynomial. -/
theorem slope_degree (hb : A.BoundedOccurrence D) : (slope D A).natDegree ≤ 3 * D + 1 :=
  table_degree hb _ fun i => (natDegree_C_mul_le _ _).trans (natDegree_T ℤ i).le

/-- Degree of the signed polynomial. -/
theorem wave_degree (hb : A.BoundedOccurrence D) : (wave D A).natDegree ≤ 3 * D + 1 := by
  apply table_degree hb
  intro i
  rw [waveRow, natDegree_U, sub_add_cancel]
  exact Nat.sub_le _ _

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
