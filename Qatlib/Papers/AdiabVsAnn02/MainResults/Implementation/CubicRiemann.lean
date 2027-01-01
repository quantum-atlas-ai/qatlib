/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Passage from local limits to sums on a bounded interval

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}

/-- Negligible errors on local cells remain negligible after mesh integration.
The statement only requires control for converging sequences of sites. -/
theorem small_cells (hU : (U : Filter ℕ) ≤ atTop) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R)
    (h : ∀ I : ℕ → ℕ, ∀ z : ℝ, Tendsto (fun n => zoom n a (I n)) U (𝓝 z) →
      Tendsto (fun n => X n (I n)) U (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ cells n a R, X n i*widthAt n) U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let d := ε/(2*R+1)
  have hd : 0 < d := by unfold d; positivity
  have hk : ∀ᶠ n in U, ∀ i, |zoom n a i| ≤ R+1 → |X n i| < d := by
    apply uniform_zoom
    intro I z _ hz
    have he' := (h I z hz).abs
    rw [abs_zero] at he'
    exact he'.eventually (gt_mem_nhds hd)
  filter_upwards [hk,(cells_range ha.1 hr).filter_mono hU,
    ((cells_length ha hr).mono_left hU).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n hn ht hm
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  have hc : (∑ i ∈ cells n a R, |X n i*widthAt n|) ≤
      ∑ _i ∈ cells n a R, d*widthAt n := by
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (show 0 ≤ widthAt n from sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hn i (ht.1 i hi)).le (sqrt_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_left_comm] at hc
  exact (hc.trans_lt (mul_lt_mul_of_pos_left hm hd)).trans_eq
    (div_mul_cancel₀ _ (by positivity : 2*R+1 ≠ 0))

/-- Exact summation of the reference cell densities. -/
theorem density_cells (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R) (γ : ℝ) :
    Tendsto (fun n => ∑ i ∈ cells n a R, density n a γ i*widthAt n)
      atTop (𝓝 (areaTo γ R-areaTo γ (-R))) := by
  have h₁ := (area_derivative γ R).continuousAt.tendsto.comp (zoom_target le_rfl ha.1 R)
  have h₂ := (area_derivative γ (-R)).continuousAt.tendsto.comp (zoom_target le_rfl ha.1 (-R))
  apply (h₁.sub h₂).congr'
  filter_upwards [cells_inside ha hr,eventually_ge_atTop 1] with n hi hn
  simp only [density,div_mul_cancel₀ _ (width_pos hn).ne']
  exact (sum_Ico_sub (fun i => areaTo γ (zoom n a i)) hi.1.le).symm

/-- Inner products over a finite block of scaled cells. -/
def pairing (P : Finset ℕ) (f g : ℕ → ℝ) := ∑ i ∈ P, f i*g i

/-- Local overlap on a bounded interval of the expanded coordinate. -/
theorem ProfileAt.block (hx : ProfileAt U a γ α X) (hy : ProfileAt U a γ β Y)
    (hU : (U : Filter ℕ) ≤ atTop) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R) :
    Tendsto (fun n => pairing (cells n a R) (X n) (Y n)) U
      (𝓝 (α*β*(areaTo γ R-areaTo γ (-R)))) := by
  let D := fun n i => X n i/unitAt n*(Y n i/unitAt n)-α*β*density n a γ i
  have hz := small_cells (X := D) hU ha hr (by
    intro I z he
    have h := ((hx I z he).mul (hy I z he)).sub
      ((density_limit hU γ he).const_mul (α*β))
    rw [mul_mul_mul_comm α, bell_sq,sub_self] at h
    exact h)
  have ht := hz.add (((density_cells ha hr γ).mono_left hU).const_mul (α*β))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with n hn
  rw [pairing,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold D
  rw [sub_mul,div_mul_div_comm,← sq,unit_sq,div_mul_cancel₀ _ (width_pos hn).ne']
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
