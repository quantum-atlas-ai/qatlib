/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PropTestGraph10.MainResults.Model.PolynomialApprox
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # The posthoc constant in the historical degree lower-bound header

The literal target chooses c after a fixed polynomial, degree and delta.
It only needs a positive degree, obtained from the actual value gap.
This proves no uniform Paturi bound and earns no source lower-bound credit.
-/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.PropTestGraph10.PolyDomainRows
open Qatlib.Papers.PropTestGraph10.MainResults.Model

/-- An actual degree-zero polynomial model has equal values at any two inputs. -/
theorem constantZero (f : ℕ → ℕ → ℝ) (hf : PolyDeg f 0) (M l M' l' : ℕ) :
    f M l=f M' l' := by
  obtain ⟨coeff,_hcoeff,he⟩ := hf
  rw [he M l, he M' l']
  norm_num

/-- A genuine positive value gap forces the supplied actual polynomial degree to be positive. -/
theorem degreePositive (f : ℕ → ℕ → ℝ) (a N : ℕ) (ε : ℝ) (D : ℕ)
    (hε : 0 < ε) (hd : PolyDeg f D) (hg : ε ≤ |f (a*N) 1-f (a*N) 2|) : 0 < D := by
  by_contra h
  have hz : D=0 := Nat.eq_zero_of_not_pos h
  subst D
  rw [constantZero f hd (a*N) 1 (a*N) 2, sub_self, abs_zero] at hg
  exact (not_le_of_gt hε) hg

/-- The complete literal old Lemma4 target follows with a constant depending on the fixed degree and delta; it is not uniform asymptotic coverage. -/
theorem literalOld (f : ℕ → ℕ → ℝ) (a N : ℕ) (ε δ : ℝ) (D : ℕ)
    (hε : 0 < ε) (hδ : 0 < δ) (hdeg : PolyDeg f D)
    (hgap : ε ≤ |f (a*N) 1-f (a*N) 2|)
    (_hbound : ∀ M l : ℕ, IsDeltaGood a N δ M l → |f M l| ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c*Real.sqrt δ ≤ (D : ℝ) := by
  have hd := degreePositive f a N ε D hε hdeg hgap
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  refine ⟨(D : ℝ)/Real.sqrt δ, div_pos (Nat.cast_pos.mpr hd) hs, ?_⟩
  calc
    ((D : ℝ)/Real.sqrt δ)*Real.sqrt δ = (D : ℝ) := div_mul_cancel₀ _ (ne_of_gt hs)
    _ ≤ (D : ℝ) := le_rfl

end QatlibTests.Papers.PropTestGraph10.PolyDomainRows
