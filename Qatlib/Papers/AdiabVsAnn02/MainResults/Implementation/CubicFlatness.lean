/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicPathCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform local flattening and boundedness at the rounded center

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

/-- Value of the scaled quotient at the specified mesh point. -/
def amplitude (q : ℕ) (t a b : ℝ) (S : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (n i : ℕ) :=
  quotientAt n (sample q n t a b (S n) 0) (X n) i

/-- Central amplitude including the local normalization. -/
def anchorValue (q : ℕ) (t a b : ℝ) (S : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (n : ℕ) :=
  amplitude q t a b S X n (grid a n)

/-- Uniform flatness on compact windows in the expanded coordinate. -/
theorem Branch.flat (h : Branch U q t κ S A X) (hw : Wing q t a b)
    (hr : 0 < R) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ i, |zoom n a i| ≤ R →
      |amplitude q t a b S X n i-anchorValue q t a b S X n| < ε := by
  obtain ⟨r,hf⟩ := hw.window
  obtain ⟨C,_,hc⟩ := h.controls hw hf
  obtain ⟨d,hd,ht⟩ := h.local_links hw R hf.pos
  have hu := (zoom_center h.large hw.start.1).abs
  rw [abs_zero] at hu
  have hg := (width_limit.mono_left h.large).const_mul (C/d^3)
  rw [mul_zero] at hg
  filter_upwards [h.low,hc,ht,hu.eventually (gt_mem_nhds hr),
    hg.eventually (gt_mem_nhds (pow_pos he 2)),(eventually_ge_atTop 1).filter_mono h.large]
    with n hl hm hb hi hh hn
  intro i hik
  have hn' := ratio_cost hn hl.time.2.le (sample_pos q n t a b (S n) 0) hd hb hi.le hik (X n)
  have hq := normalize_cost hn hd
    (hn'.trans (mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg n)))
  exact lt_of_not_ge fun hv =>
    (hq.trans_lt hh).not_ge ((pow_le_pow_left₀ he.le hv 2).trans_eq (sq_abs _))

/-- At least one sample in the central block is no larger than n⁻¹ᐟ⁴. -/
theorem light_site (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, portion n f = 1 →
      ∃ i, |zoom n a i| ≤ 2 ∧ |f i| ≤ unitAt n := by
  filter_upwards [cells_inside ha zero_lt_one,cells_range ha.1 zero_lt_one,
    (cells_length ha zero_lt_one).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2*1))]
    with n hn hs hh
  intro f hf
  by_contra! ht
  have h₁ : cells n a 1 ⊆ range (n+1) :=
    fun i hi => mem_range.mpr (((mem_Ico.mp hi).2.trans hn.2).trans (Nat.lt_succ_self _))
  have h₂ : (∑ _i ∈ cells n a 1, widthAt n) ≤ portion n f := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro i hi
    have hp := ht i ((hs.1 i hi).trans (by norm_num))
    rw [← unit_sq]
    exact (pow_le_pow_left₀ (sqrt_nonneg _) hp.le 2).trans_eq (sq_abs _)
  rw [sum_const,nsmul_eq_mul,hf] at h₂
  exact hh.not_ge h₂

/-- Compactness of the normalized amplitudes, without choosing a sign
for the second eigenvector. -/
theorem Branch.center_limit (h : Branch U q t κ S A X) (hw : Wing q t a b) :
    ∃ α : ℝ, Tendsto (anchorValue q t a b S X) U (𝓝 α) := by
  obtain ⟨r,hr⟩ := hw.window
  obtain ⟨d,hd,hb⟩ := h.local_links hw 2 hr.pos
  suffices ∀ᶠ n in U, |anchorValue q t a b S X n| ≤ 1/d+1 by
    obtain ⟨α,_,he⟩ := compact_limit (S := anchorValue q t a b S X)
      (this.mono fun _ hn => abs_le.mp hn)
    exact ⟨α,he⟩
  filter_upwards [hb,h.flat hw (by norm_num : (0:ℝ) < 2) zero_lt_one,
    (light_site hw.start).filter_mono h.large,h.low,(eventually_ge_atTop 1).filter_mono h.large]
    with n hg ht hi hf hn
  obtain ⟨i,hu,hv⟩ := hi (X n) hf.unit
  have hp := (hg i hu).2.2.1
  have hm : |amplitude q t a b S X n i| ≤ 1/d := by
    rw [amplitude,quotientAt,abs_div,abs_div,abs_of_pos (unit_pos hn),
      abs_of_pos (hd.trans_le hp),div_le_iff₀ (unit_pos hn),div_le_iff₀ (hd.trans_le hp)]
    apply hv.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) (unit_pos hn).le))
    rw [mul_right_comm,one_div,inv_mul_cancel₀ hd.ne',one_mul]
  have he := (abs_le.mp (abs_abs_sub_abs_le (amplitude q t a b S X n i)
    (anchorValue q t a b S X n))).1
  linarith only [hm,he,ht i hu]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
