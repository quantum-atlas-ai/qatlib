/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.EnergyForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Energy dissipation for a continuous nonincreasing hopping rate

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

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Continuity of the instantaneous energy without any differentiability
assumption on the rate. -/
theorem expectation_continuous (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ) :
    Continuous (fun t => expectation w (γ t) (searchState w γ t)) := by
  have hv := searchState_continuous w h
  have hk : Continuous (fun t => kinetic (searchState w γ t)) := by
    unfold kinetic
    refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
    have hu : Continuous (fun t => Inner (mode m) (searchState w γ t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (component_deriv (mode m) (searchState_deriv w h t)).continuousAt
    exact hu.norm.pow 2
  exact (h.mul hk).sub (((continuous_apply w).comp hv).norm.pow 2)

/-- At each time x, the energy with the hopping frozen at γ(x)
majorizes the future instantaneous energy. This yields a one-sided
slope bound even at nonsmooth points of the rate. -/
theorem energy_slope (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {a b x r : ℝ} (hm : AntitoneOn γ (Set.Icc a b)) (hx : x ∈ Set.Ico a b)
    (hr : 0 < r) :
    ∃ᶠ z in 𝓝[>] x, slope (fun t => expectation w (γ t) (searchState w γ t)) x z < r := by
  have hf := ((frozen_deriv w h x).hasDerivWithinAt (s:=Set.Ici x)).liminf_right_slope_le hr
  refine (hf.and_eventually (show ∀ᶠ z in 𝓝[>] x, z ∈ Set.Ioc x b from
    Ioc_mem_nhdsGT hx.2)).mono ?_
  intro z hz
  have he := expectation_mono w (searchState w γ z)
    (hm ⟨hx.1,hx.2.le⟩ ⟨hx.1.trans hz.2.1.le,hz.2.2⟩ hz.2.1.le)
  apply lt_of_le_of_lt _ hz.1
  rw [slope_def_field,slope_def_field]
  exact div_le_div_of_nonneg_right (sub_le_sub he (le_refl _)) (sub_nonneg.mpr hz.2.1.le)

/-- Lowering γ cannot increase the instantaneous expectation of the
actual search Hamiltonian. -/
theorem energy_descent (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (hm : AntitoneOn γ (Set.Icc a b)) :
    expectation w (γ b) (searchState w γ b) ≤ expectation w (γ a) (searchState w γ a) := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (B:=fun _ => expectation w (γ a) (searchState w γ a)) (B':=fun _ => 0)
    (expectation_continuous w h).continuousOn (le_refl _) continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    (fun _ hx _ hr => energy_slope w h hm hx hr) (Set.right_mem_Icc.mpr hab)

/-- The input has no kinetic energy. -/
theorem kinetic_uniform (n d : ℕ) [NeZero n] :
    kinetic (Uniform (V n d)) = 0 := by
  apply Complex.ofReal_injective
  have he := kinetic_form (Uniform (V n d))
  rw [periodicLap_uniform,← Complex.ofReal_sum] at he
  rw [kinetic,← he,Complex.ofReal_zero]
  simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct]

/-- The marking probability bounds the kinetic contribution at every
time during any continuous descent, even from an unbounded family of
starting rates. -/
theorem kinetic_control (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) :
    γ t * kinetic (searchState w γ t) ≤ hit w γ t := by
  have he := energy_descent w h ht hm
  rw [searchState_start,expectation,expectation,kinetic_uniform,mul_zero] at he
  unfold hit
  linarith [sq_nonneg ‖Uniform (V n d) w‖]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
