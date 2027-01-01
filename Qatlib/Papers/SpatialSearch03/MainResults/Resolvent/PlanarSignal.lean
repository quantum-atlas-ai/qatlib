/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CubicSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Planar ground-state scaling and the corrected duration bound

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem planar_detuning_eq (A a : ℝ) (k : ℕ) :
    scaledDetuning (k+1) 2 (planarCoupling (A+a) (k+1)) = A+a - planarOffset k := by
  rw [scaledDetuning,div_self (by positivity),one_mul,planarCoupling,planarOffset]
  ring

/-- With the additive constant fixed by the first moment, the energy
coefficient in units of log N/N is πx, where G₂(x) = a. -/
theorem planar_ground_limit {A : ℝ} (hA : Tendsto planarOffset atTop (𝓝 A)) (a : ℝ)
    {x : ℝ} (hx : x < 0) (ha : limitResponse 2 x = a) :
    Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^2 *
        branchEnergy (k+1) 2 (planarCoupling (A+a) (k+1)) / planarLog (k+1))
      atTop (𝓝 (π*x)) := by
  have hg := (planarCoupling_limit (A+a)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun k : ℕ => scaledDetuning (k+1) 2 (planarCoupling (A+a) (k+1)))
      atTop (𝓝 a) := by
    simp_rw [planar_detuning_eq]
    have h := (tendsto_const_nhds (x:=A+a)).sub hA
    rwa [show A+a-A = a by ring] at h
  have hu := groundPoint_limit (by decide) hx ha (hg.eventually (eventually_gt_atTop 0)) ht
  have hl := planarLog_limit.comp (tendsto_add_atTop_nat 1)
  have hw := (tendsto_const_nhds (x:=planarRate)).add (hl.const_div_atTop (A+a))
  rw [add_zero] at hw
  have hf := (hw.const_mul (4*π^2)).mul hu
  rw [show 4*π^2*planarRate = π by unfold planarRate;field_simp] at hf
  refine hf.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with k hk
  have hp : 0 < planarLog (k+1) := hk
  simp only [Function.comp_apply,branchEnergy_rescaled,planarCoupling]
  field_simp

theorem planar_level_bound {A : ℝ} (hA : Tendsto planarOffset atTop (𝓝 A)) (a : ℝ)
    {x : ℝ} (hx : x < 0) (ha : limitResponse 2 x = a) :
    ∀ᶠ k : ℕ in atTop, 0 < planarCoupling (A+a) (k+1) ∧ 0 < planarLog (k+1) ∧
      ((k+1:ℕ):ℝ)^2 * (-branchEnergy (k+1) 2 (planarCoupling (A+a) (k+1))) <
        2*π * |x| * planarLog (k+1) := by
  have ht := planar_ground_limit hA a hx ha
  have hu : 2*π*x < π*x := by linarith [mul_neg_of_pos_of_neg pi_pos hx]
  filter_upwards [ht.eventually (Ioi_mem_nhds hu),
    ((planarCoupling_limit (A+a)).comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop 0),
    (planarLog_limit.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop 0)] with k hk hg hl
  have hp : 0 < planarLog (k+1) := hl
  refine ⟨hg,hp,?_⟩
  rw [abs_of_neg hx,mul_neg,mul_neg,neg_mul]
  exact neg_lt_neg ((lt_div_iff₀ hp).mp hk)

/-- The doubled argument in (113) makes the actual energy smaller in
magnitude than the one used for (114). The displayed amplitude bound remains
valid, as does (115) with the unit preparation charge. -/
theorem planar_signal_and_cost {A : ℝ} (hA : Tendsto planarOffset atTop (𝓝 A))
    (a : ℝ) {x : ℝ} (hx : x < 0) (ha : limitResponse 2 x = a) :
    ∀ᶠ k : ℕ in atTop, ∀ w : V (k+1) 2, ∀ t : ℝ,
      let g := planarCoupling (A+a) (k+1)
      let C := 4*π * |x| * planarLog (k+1)
      ‖signal g w t‖ * ((k+1:ℕ):ℝ) ≤ C ∧
      (0 ≤ t → ((k+1:ℕ):ℝ)^2 / C ≤ (1+t) / success g w t) := by
  filter_upwards [planar_level_bound hA a hx ha] with k hk w t
  obtain ⟨hg,hl,hn⟩ := hk
  let g := planarCoupling (A+a) (k+1)
  let C := 4*π * |x| * planarLog (k+1)
  have hc : 0 < C := by
    have hu := abs_pos.mpr hx.ne
    unfold C
    positivity
  have hs : ‖signal g w t‖ * ((k+1:ℕ):ℝ) ≤ C := by
    have h := branchEnergy_signal hg w t
    rw [Real.sqrt_sq (by positivity)] at h
    unfold C g
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (k+1))]
  refine ⟨hs,?_⟩
  intro ht
  rw [div_le_div_iff₀ hc (success_pos hg w t)]
  have hu := paid_trials g w ht (C:=C)
    (by rw [Real.sqrt_sq (by positivity)];exact hs)
  rwa [mul_comm (1+t)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
