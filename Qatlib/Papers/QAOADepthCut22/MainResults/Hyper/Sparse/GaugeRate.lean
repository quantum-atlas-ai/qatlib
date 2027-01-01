/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Endpoint
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.ClassicalInput
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.SparseBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Absorbing the endpoint union bound into the exponential rate

The loss n+1 is uniform over all three clause counts. Thus a single
coupled gap input suffices for the entire sparse geometry hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Real

/-- An exponential rate with a larger constant absorbs the n+1
possible prefix rephasings at the independent endpoint. -/
theorem gauge_rate {C : ℝ} (hc : 0 < C) : ∃ B, C ≤ B ∧
    ∀ n : ℕ, ((n:ℝ)+1) * rare C n ≤ rare B n := by
  let B := (2*C+1)*(C+1)
  have he : 2*C ≤ B := by
    unfold B
    nlinarith [sq_nonneg C]
  refine ⟨B,by linarith,fun n => ?_⟩
  have hnom : ((n:ℝ)+1) * C ≤ B * exp ((n:ℝ)/(2*C)) := by
    have h := add_one_le_exp ((n:ℝ)/(2*C))
    have ha := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*C*C)
    rw [add_mul,one_mul,show (n:ℝ)/(2*C)*(2*C*C) = n*C by field_simp] at ha
    have ht : 1 ≤ exp ((n:ℝ)/(2*C)) := Real.one_le_exp_iff.mpr (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left ht hc.le
    have h₂ : 2*C*C+C ≤ B := by unfold B; nlinarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos ((n:ℝ)/(2*C))).le
    linarith only [ha,h₁,h₃,sq_nonneg C]
  unfold rare
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hnom (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add,show (n:ℝ)/(2*C) + -(n/C) = -(n/(2*C)) by field_simp;ring]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by positivity) he))) (by unfold B;positivity)

/-- A coupled gap at each sparse interpolation point gives both the
gap and the endpoint input required by the preceding proof. -/
theorem geometry_of_gap {k t : ℕ} {a b θ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hg : gapInput k t a b θ) : Geometry k t θ := by
  refine ⟨a,b,ha,hab,hb,fun L hL => ?_⟩
  obtain ⟨C,hC,hg⟩ := hg L hL
  obtain ⟨B,hB,hr⟩ := gauge_rate hC
  refine ⟨B,hC.trans_le hB,?_⟩
  have hs := (tendsto_natCast_atTop_atTop.comp (sizes_grow k hL)).const_mul_atTop
    (sub_pos.mpr hab)
  filter_upwards [hg,hs.eventually (eventually_ge_atTop 2),
    (sizes_grow k hL).eventually (eventually_gt_atTop 0)] with j hj hs hn
  constructor
  · intro i hi
    rw [← literal_law]
    exact (hj i hi).trans (ENNReal.ofReal_le_ofReal (rare_mono hC hB _))
  · have he := hj L le_rfl
    rw [Nat.sub_self,zero_mul] at he
    exact (endpoint_of_gap ha hn hs k _ θ _ he).trans (ENNReal.ofReal_le_ofReal (hr _))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
