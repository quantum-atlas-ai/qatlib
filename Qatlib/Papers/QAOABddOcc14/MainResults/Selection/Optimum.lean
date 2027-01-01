/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Nodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact optimum at fixed mixer from local tables and real roots
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open Polynomial Polynomial.Chebyshev

open GridBound (width)
open Set

/-- Exact reduction in the real-root and comparison model. Besides
the two endpoints, at most two candidates per real polynomial root
are needed. This result does not charge a bit cost for finding roots. -/
theorem exact_list (hm : 0 < A.numEquations) (hd : 0 < D) :
    ∃ γ ∈ candidates A D, ∀ φ : ℝ, |φ| ≤ width D → value A φ ≤ value A γ := by
  have hw : 0 ≤ width D := by unfold width; positivity
  obtain ⟨γ,hg,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (neg_le_self hw)) (continuous A).continuousOn
  have hg' := abs_le.mpr hg
  refine ⟨γ,?_,fun φ hφ => hmax (abs_le.mp hφ)⟩
  rcases hg.1.eq_or_lt with h₁|h₁
  · subst γ
    exact Finset.mem_filter.mpr ⟨by simp,hg'⟩
  rcases hg.2.eq_or_lt with h₂|h₂
  · subst γ
    exact Finset.mem_filter.mpr ⟨by simp,hg'⟩
  exact include_local hm hd hg' (hmax.isLocalMax (Icc_mem_nhds h₁ h₂))

/-- Any maximal entry of the finite list solves the continuous problem
for (7) on the entire printed interval. -/
theorem finite_max (hm : 0 < A.numEquations) (hd : 0 < D) {γ : ℝ}
    (h : γ ∈ candidates A D) (ht : ∀ y ∈ candidates A D, value A y ≤ value A γ) :
    |γ| ≤ width D ∧ ∀ φ : ℝ, |φ| ≤ width D →
      qaoaExp A (-φ) (Real.pi/4) ≤ qaoaExp A (-γ) (Real.pi/4) := by
  obtain ⟨y,hy,hu⟩ := exact_list hm hd
  exact ⟨(Finset.mem_filter.mp h).2,fun φ hφ => (hu φ hφ).trans (ht y hy)⟩

/-- The number of values in the full collection of local lookup tables. -/
theorem table_size (hb : A.BoundedOccurrence D) :
    (∑ p ∈ presentTriples A, Fintype.card (Row A p)) ≤ A.numEquations * 2^(6*D+3) := by
  refine (Finset.sum_le_sum (fun _ hp => row_count hp hb)).trans_eq ?_
  rw [Finset.sum_const,smul_eq_mul]
  rfl

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
