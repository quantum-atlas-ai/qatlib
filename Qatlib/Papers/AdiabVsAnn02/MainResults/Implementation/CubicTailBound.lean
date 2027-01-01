/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicRegions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative tail control and removal of the local radius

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

/-- Finite mixed products in the tail are controlled by the two moments. -/
theorem tail_estimate {H : Finset ℕ} (hr : 0 < R)
    (hm : ∀ i, i ∉ cells n a R → R/2 ≤ |zoom n a i|) (hi : cells n a R ⊆ H)
    (hf : ∑ i ∈ H, zoom n a i^2*f i^2 ≤ L) (hg : ∑ i ∈ H, zoom n a i^2*g i^2 ≤ M) :
    |pairing H f g-pairing (cells n a R) f g| ≤ 4*(L+M)/R^2 := by
  have hp (i : ℕ) (he : i ∉ cells n a R) :
      |f i*g i| *R^2 ≤ 4*(zoom n a i^2*f i^2+zoom n a i^2*g i^2) := by
    have hz := pow_le_pow_left₀ (half_pos hr).le (hm i he) 2
    rw [sq_abs] at hz
    have hh : |f i*g i| ≤ f i^2+g i^2 := by
      rw [abs_le]
      constructor <;> linarith only [sq_nonneg (f i+g i),sq_nonneg (f i-g i),
        sq_nonneg (f i),sq_nonneg (g i)]
    have hc := mul_le_mul hh (show R^2 ≤ 4*zoom n a i^2 by linarith only [hz])
      (sq_nonneg _) (by positivity)
    linarith only [hc]
  rw [pairing,pairing,← sum_sdiff_eq_sub hi,le_div_iff₀ (pow_pos hr 2)]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _))
  rw [sum_mul]
  refine (sum_le_sum (s := H \ cells n a R) fun i he => hp i (mem_sdiff.mp he).2).trans ?_
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hf)
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hg)

/-- A useful two-limit criterion, keeping the outer radius real and
the sequence filter arbitrary. -/
theorem pass_radius {D : ℝ → ℕ → ℝ} {I B : ℝ → ℝ}
    (h₁ : Tendsto I atTop (𝓝 x)) (h₂ : Tendsto B atTop (𝓝 0))
    (h₃ : ∀ R : ℝ, 0 < R → Tendsto (D R) l (𝓝 (I R)))
    (h₄ : ∀ R : ℝ, 0 < R → ∀ᶠ n in l, |S n-D R n| ≤ B R) :
    Tendsto S l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨R,hr,hi,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Metric.tendsto_nhds.mp h₁ _ hd).and (h₂.eventually (gt_mem_nhds hd)))).exists
  filter_upwards [h₄ R hr,Metric.tendsto_nhds.mp (h₃ R hr) _ hd] with n hn hm
  rw [Real.dist_eq] at hi hm ⊢
  exact (abs_sub_le _ (D R n) _).trans_lt (by
    linarith only [hn,hb,hi,hm,abs_sub_le (D R n) (I R) x])

/-- The full overlap on a region equals the limiting central amplitudes
times the exact Gaussian integral. -/
theorem ProfileAt.region (hx : ProfileAt U a γ α X) (hy : ProfileAt U a γ β Y)
    (hU : (U : Filter ℕ) ≤ atTop) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < γ)
    (hp : Region U a b P) (h₁ : 0 < L) (h₂ : 0 < M)
    (hf : ∀ᶠ n in U, moment a b n (X n) ≤ L*step n)
    (hk : ∀ᶠ n in U, moment a b n (Y n) ≤ M*step n) :
    Tendsto (fun n => pairing (P n) (X n) (Y n)) U (𝓝 (α*β*areaAt γ)) := by
  obtain ⟨C,_,hc⟩ := hp.tight hU ha h₁ hf
  obtain ⟨D,_,hd⟩ := hp.tight hU ha h₂ hk
  refine pass_radius (D := fun R n => pairing (cells n a R) (X n) (Y n))
    ((area_limit hg).const_mul (α*β)) (B := fun R => 4*(C+D)/R^2)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
    (fun _ hr => hx.block hy hU ha hr) ?_
  intro R hr
  filter_upwards [hc R hr,hd R hr,(cells_range ha.1 hr).filter_mono hU] with n hu hv hm
  exact tail_estimate hr hm.2 hu.1 hu.2 hv.2

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
