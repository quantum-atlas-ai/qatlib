/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BiasedPricing
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Reliability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unlimited means versus finite caps in the two editions

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Filter Topology

/-- In the balanced scheme even a very large cap leaves a uniformly bounded
mean at each positive starting success f. -/
theorem balanced_bound (hf : 0 < f) (n : ℕ) :
    balanced (1-f) n ≤ 1 + 1/(2*f) := by
  rw [← half_price,sub_sub_cancel,show 2*f = 4*(f/2) by ring]
  exact uniform_price (by positivity) _

/-- A concrete family of caps whose errors vanish, yet whose mean is
at most 3/(2f). Zero is excluded because it is an inaccessible target. -/
theorem affordable {F : ℕ → ℝ} (hz : Tendsto F atTop (𝓝 0))
    (hp : ∀ j, 0 < F j) (hu : ∀ j, F j ≤ 1) :
    (∀ j, balanced (1-F j) ⌈1/(F j)^2⌉₊ ≤ 3/(2*F j)) ∧
    Tendsto (fun j => miss (F j) (⌈1/(F j)^2⌉₊+1)) atTop (𝓝 0) := by
  constructor
  · intro j
    refine (balanced_bound (hp j) _).trans ?_
    have hf := hp j
    field_simp
    linarith only [hu j]
  · apply (reliable_iff hz (Eventually.of_forall fun j => (hp j).le)).mpr
    refine tendsto_atTop.2 fun a => ?_
    have ht := hz.const_mul a
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
    have hf := hp j
    have ha : a ≤ 1 / F j := (le_div_iff₀ hf).mpr hj.le
    have hb := Nat.le_ceil (1/(F j)^2)
    have he : 1/F j = (1/(F j)^2) * F j := by field_simp
    push_cast
    rw [he] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right hb hf.le,hf]

/-- Classical expected calls tend to 1/f as the cap grows without bound. -/
theorem classical_limit (h₀ : 0 < f) (h₁ : f ≤ 1) :
    Tendsto (series (1-f)) atTop (𝓝 (1/f)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₁)
    (by linarith : 1-f < 1)
  have eq : series (1-f) = fun n => (1-(1-f)^n)/f := by
    funext n
    rw [quotient (by linarith),sub_sub_cancel]
  rw [eq]
  simpa only [sub_zero] using (ht.const_sub 1).div_const f

/-- With the always-active ancilla and 0<f<1, the claimed fourfold factor
is a limit of average ratios, not a finite-budget guarantee. -/
theorem limit_ratio (h₀ : 0 < f) (h₁ : f < 1) :
    Tendsto (fun n => series (1-f) n / priceAt f n) atTop (𝓝 (4/(4*f+1))) := by
  have ht := (classical_limit h₀ h₁.le).div (infinite_price h₀ h₁) (by positivity)
  rw [show (1/f) / (1+1/(4*f)) = 4/(4*f+1) by field_simp] at ht
  exact ht

/-- In the v3 unlimited comparison, improvement requires ε>1/4. -/
theorem improved (h : 0 < f) :
    1 + 1/(4*f) < 1/f ↔ 1/4 < 1-f := by
  field_simp
  constructor <;> intro he <;> linarith

/-- Limit of the average ratio as the marked weight tends to zero. -/
theorem fourfold {F : ℕ → ℝ} (hz : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun j => 4/(4*F j+1)) atTop (𝓝 4) := by
  have ht := (tendsto_const_nhds (x := (4:ℝ))).div ((hz.const_mul 4).add_const 1) (by norm_num)
  rw [mul_zero,zero_add,div_one] at ht
  exact ht

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
