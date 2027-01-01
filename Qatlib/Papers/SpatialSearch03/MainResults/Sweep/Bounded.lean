/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.BoxTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A side-squared lower bound for any bounded time-dependent hopping

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- At a bounded rate success forces the box inequality on the entire
time interval. The rate may change sign and oscillate. -/
theorem bounded_box (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hb : ∀ s ∈ Set.Icc 0 t, |γ s| ≤ R)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    {r : ℕ} (hr : r ≤ n) (hx : 3 ≤ Real.sqrt ((r:ℝ)^d)*(p/16)) :
    (n:ℝ)^2 ≤ R*boxConstant d r*t := by
  have ha := zero_mode_drop w (searchState_normalized w h t) hh hn
  have hu := test_inequality w h (by unfold boxConstant; positivity) (boxTest_energy hr)
    zero_le_one (boxTest_cap n d r) ht hb
  rw [boxTest_sq d hr,searchState_start,mag_uniform,sub_zero,← mul_div_assoc R,
    div_mul_eq_mul_div] at hu
  have hz := mul_le_mul_of_nonneg_left
    (by linarith : p/16 ≤ 1 - mag (searchState w γ t) 0) (Real.sqrt_nonneg ((r:ℝ)^d))
  have h1 : 1 ≤ R*boxConstant d r*t/(n:ℝ)^2 := by linarith
  rwa [one_le_div (volume_pos n 2)] at h1

/-- For every fixed positive dimension and bounded hopping strength,
a time lower bound Ω(n²) holds with no monotonicity or tracking
assumption. In dimension two this already excludes sublinear search. -/
theorem bounded_lower (hd : 0 < d) {p R : ℝ} (hp : 0 < p) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ (w : V n d) (γ : ℝ → ℝ) (t : ℝ), Continuous γ → 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, |γ s| ≤ R) → p ≤ hit w γ t → (n:ℝ)^2 ≤ C*t := by
  obtain ⟨r,hu,hx⟩ := test_radius hd hp
  have hn : Tendsto (fun n : ℕ => p*(n:ℝ)^d) atTop atTop :=
    ((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  refine ⟨R*boxConstant d r,by unfold boxConstant; positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,hn.eventually (eventually_ge_atTop 4)] with n hg hs
  intro inst w γ t h ht hb hh
  exact bounded_box w h ht hb hp hs hh hg hx

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
