/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Lemma1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator estimates for absolutely continuous paths

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

open AbsolutelyContinuousOnInterval

/-- Absolute continuity of the product uses only submultiplicativity.
This includes the induced operator norm on complex matrices. -/
theorem multiply {R : Type*} [NormedRing R] {f g : ℝ → R}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f t * g t) a b := by
  obtain ⟨C,hC⟩ := hf.exists_bound
  obtain ⟨D,hD⟩ := hg.exists_bound
  have h (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      dist (f x * g x) (f y * g y) ≤ C * dist (g x) (g y) + D * dist (f x) (f y) := by
    refine (dist_triangle _ (f x * g y) _).trans ?_
    simp only [dist_eq_norm,← mul_sub,← sub_mul]
    exact add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (by
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_left (hD y hy) (norm_nonneg _)))
  unfold AbsolutelyContinuousOnInterval at hf hg
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    (by simpa using (hg.const_mul C).add (hf.const_mul D))
  rw [eventually_inf_principal]
  filter_upwards with (n,F) hF
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [disjWithin,mem_ofPred_eq] at hF
  exact Finset.sum_le_sum fun i hi => h _ _ (hF.1 i hi).1 (hF.1 i hi).2

/-- A scalar norming functional suffices for the integral estimate, so no
continuity of the generator and no derivative at its jump points is required. -/
theorem variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {c : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hc : IntervalIntegrable c volume a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioc a b → ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ c t) :
    ‖f b - f a‖ ≤ ∫ t in a..b, c t := by
  obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (f b - f a)
  have h := L.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hm : ∀ᵐ t : ℝ, t ∈ Ioc a b → ‖deriv (L ∘ f) t‖ ≤ c t := by
    filter_upwards [hd] with t ht
    intro hi
    obtain ⟨v,hv,hb⟩ := ht hi
    rw [(L.hasFDerivAt.comp_hasDerivAt t hv).deriv]
    exact (L.le_opNorm v).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hb)
  have hu := intervalIntegral.norm_integral_le_of_norm_le hab hm hc
  rw [h.integral_deriv_eq_sub,Function.comp_apply,Function.comp_apply,← map_sub,he,
    RCLike.ofReal_real_eq_id,id_eq,Real.norm_eq_abs,abs_norm] at hu
  exact hu

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
