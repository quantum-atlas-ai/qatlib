/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A compact comparison for near minimizers of the scalar potential
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- A continuous function strictly positive on the zero set of a
continuous nonnegative cost has a positive lower bound after adding
a fixed positive multiple of the cost. -/
theorem penalize {X : Type} [TopologicalSpace X] {A : Set X}
    (ha : IsCompact A) (hne : A.Nonempty) (f z : X → ℝ)
    (hf : Continuous f) (hz : Continuous z)
    (h₀ : ∀ x ∈ A, 0 ≤ z x) (hp : ∀ x ∈ A, z x = 0 → 0 < f x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ A, a ≤ f x + b*z x := by
  obtain ⟨u,hu,he⟩ := ha.exists_isMinOn hne (hf.max hz).continuousOn
  obtain ⟨v,_,hv⟩ := ha.exists_isMinOn hne hf.continuousOn
  let a := max (f u) (z u)
  have ha' : 0 < a := by
    rcases (h₀ u hu).eq_or_lt with h|h
    · exact (hp u hu h.symm).trans_le (le_max_left _ _)
    · exact h.trans_le (le_max_right _ _)
  have hb : 0 < 1+|f v|/a := by positivity
  refine ⟨a,1+|f v|/a,ha',hb,fun x hx => ?_⟩
  have ht : a ≤ max (f x) (z x) := he hx
  rcases le_max_iff.mp ht with h|h
  · exact le_add_of_le_of_nonneg h (mul_nonneg hb.le (h₀ x hx))
  have hm := mul_le_mul_of_nonneg_left h hb.le
  rw [add_mul,one_mul,div_mul_cancel₀ _ ha'.ne'] at hm
  linarith only [hm,neg_le_abs (f v),show f v ≤ f x from hv hx]

/-- Tangent-line reference separating the two problem costs. -/
def reference (q : ℕ) (s : ℝ) := bottom q s-(1-s)*ridge q

/-- The reference is continuous in the interpolation parameter. -/
theorem continuous_reference (q : ℕ) : Continuous (reference q) :=
  (continuous_bottom _).sub (by fun_prop)

/-- Signed difference between the reference and scaled problem cost
on the left, before any finite-size corrections. -/
def margin (q : ℕ) (s u : ℝ) := reference q s - s*gSym q u

/-- At a minimizer the signed difference is exactly the kinetic
energy difference times the remaining interpolation fraction. -/
theorem margin_at (hb : Best q s u) :
    margin q s u = (1-s)*(K u-ridge q) := by
  rw [margin,reference,hb.value,V]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
