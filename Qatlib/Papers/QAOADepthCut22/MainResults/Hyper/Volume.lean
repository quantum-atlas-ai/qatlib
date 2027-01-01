/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Layers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The size estimate at the end of Section 8.6

The number of vertices in just the last layer gives a logarithmic
depth estimate with an explicit coefficient. A separate scalar
example shows why the weaker premise n ≥ D^p alone does not give
the conclusion for a prescribed constant in a locality theorem.
There is no assertion here about an overlap gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {H : E → Finset V}
variable {k D p t : ℕ} (r : E) (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p)

include r hu hd hg

/-- Each exposed vertex gives D distinct new hyperedges. -/
theorem branch_count (ht : t < p) :
    (branches H r t).card = (front H r t).card * D := by
  rw [layer_union,Finset.card_biUnion (outward_disjoint hu hg ht)]
  have he := Finset.sum_congr (s₁ := front H r t) rfl fun _ hv =>
    outward_card hu hg ht hd hv
  rw [he,Finset.sum_const,smul_eq_mul]

/-- Exact number of newly exposed vertices at each successive
distance from the measured hyperedge. -/
theorem front_count (ht : t ≤ p) :
    (front H r t).card = (k+1) * (D*k)^t := by
  induction t with
  | zero => rw [root_front,hu r,pow_zero,mul_one]
  | succ t ih =>
    rw [children_union,Finset.card_biUnion (children_disjoint hu hg ht)]
    calc
      _ = ∑ _e ∈ branches H r t, k :=
        Finset.sum_congr rfl fun _ he => children_card hu hg ht he
      _ = _ := by
        rw [Finset.sum_const,smul_eq_mul,branch_count r hu hd hg ht,ih (by omega),pow_succ]
        ring

variable [Fintype V]

/-- A stronger estimate than the D^p bound quoted on page 25. -/
theorem vertices_lower : (k+1) * (D*k)^p ≤ Fintype.card V := by
  rw [← front_count r hu hd hg le_rfl]
  exact Finset.card_le_univ _

/-- The depth condition follows if the coefficient from the
external locality estimate is at least the indicated threshold. -/
theorem logarithmic_depth (hk : 0 < k) (hD : 0 < D) {ε : ℝ}
    (hε : 0 < ε) (hc : 1 ≤ ε * Real.log ((D*k:ℕ) : ℝ)) :
    (p:ℝ) < ε * Real.log (Fintype.card V : ℝ) := by
  have hn : (D*k)^p < Fintype.card V :=
    lt_of_lt_of_le (b := (k+1)*(D*k)^p) (by
      have := Nat.mul_pos hk (show 0 < (D*k)^p by positivity)
      rw [Nat.add_mul,one_mul]
      omega) (vertices_lower r hu hd hg)
  have hlog := Real.log_lt_log (show 0 < (((D*k:ℕ) : ℝ)^p) by positivity)
    (show ((D*k:ℕ) : ℝ)^p < (Fintype.card V : ℝ) by exact_mod_cast hn)
  rw [Real.log_pow] at hlog
  have ha := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) p)
  rw [mul_one,mul_left_comm] at ha
  exact lt_of_le_of_lt ha (mul_lt_mul_of_pos_left hlog hε)

omit r hu hd hg in
/-- A counterexample to the scalar inference with an unrestricted
constant. No regular hypergraph of this size is assumed to exist. -/
theorem count_alone (D p : ℕ) (hD : 1 < D) (hp : 0 < p) :
    let ε := (2 * Real.log (D:ℝ))⁻¹
    0 < ε ∧ ∃ n : ℕ, D^p ≤ n ∧ ε * Real.log (n:ℝ) < (p:ℝ) := by
  have h := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hD)
  refine ⟨by positivity,D^p,le_rfl,?_⟩
  rw [Nat.cast_pow,Real.log_pow]
  field_simp
  linarith

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
