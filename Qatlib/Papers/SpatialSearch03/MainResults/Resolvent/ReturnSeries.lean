/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnResolvent
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Positive return expansions of the angular integrals

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Integrate a nonnegative power series in the squared walk symbol.
Its sum is identified almost everywhere, allowing singular endpoints. -/
theorem returnMoment_sum {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hp : 0 < p) (hd : 2*p < d)
    (h : ∀ᵐ z ∂angular d, HasSum (fun k => w k * walkSquare z ^ k) (evenResolvent p z)) :
    HasSum (fun k => w k * returnMoment d k) (((2:ℝ)*d)^p * powerIntegral d p) := by
  obtain ⟨hi,he⟩ := evenResolvent_integral hp hd
  let F (n : ℕ) (z : Torus d) := w n * walkSquare z ^ n
  have hf (k : ℕ) : Continuous (F k) := continuous_const.mul ((walkSquare_continuous d).pow k)
  have hn (k : ℕ) (z : Torus d) : 0 ≤ F k z :=
    mul_nonneg (hw _) (pow_nonneg (sq_nonneg _) _)
  have hl := hasSum_integral_of_dominated_convergence (F:=F) F
    (fun k => (hf k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hn k z)])
    (h.mono fun _ hx => hx.summable) (hi.congr (h.mono fun _ hx => hx.tsum_eq.symm)) h
  simp only [F,integral_const_mul,he] at hl
  exact hl

/-- For d ≥ 3 the reciprocal angular integral is the full return series
divided by 2d. -/
theorem first_return_sum (hd : 3 ≤ d) :
    HasSum (returnMoment d) (2*d * continuum d) := by
  have : NeZero d := ⟨by omega⟩
  have hs : ∀ᵐ z ∂angular d, HasSum (fun k : ℕ => (1:ℝ) * walkSquare z ^ k)
      (evenResolvent 1 z) := by
    filter_upwards [walkSquare_strict d] with z hz
    simp only [one_mul,evenResolvent_one hz]
    exact hasSum_geometric_of_lt_one (walkSquare_range z).1 hz
  simpa only [one_mul,pow_one,powerIntegral,continuum] using
    returnMoment_sum (w:=fun _ => 1) (fun _ => zero_le_one) (by decide : 0 < 1) hd hs

/-- Weighted geometric series needed for the second moment. -/
theorem weighted_returns {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => (2*(k:ℝ)+1)*x^k) ((1+x)/(1-x)^2) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r:=x)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg h0])
  have hm := (h.mul_left 2).add (hasSum_geometric_of_lt_one h0 h1)
  have he : 0 < 1-x := by linarith
  convert hm using 1
  · funext k
    ring
  · field_simp
    ring

/-- For d ≥ 5 the second moment equals the weighted return series
divided by (2d)². -/
theorem second_return_sum (hd : 5 ≤ d) :
    HasSum (fun k : ℕ => (2*(k:ℝ)+1) * returnMoment d k) ((2*(d:ℝ))^2 * continuumSecond d) := by
  have : NeZero d := ⟨by omega⟩
  apply returnMoment_sum (p:=2) (fun _ => by positivity) (by decide) hd
  filter_upwards [walkSquare_strict d] with z hz
  rw [evenResolvent_two hz]
  exact weighted_returns (walkSquare_range z).1 hz

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
