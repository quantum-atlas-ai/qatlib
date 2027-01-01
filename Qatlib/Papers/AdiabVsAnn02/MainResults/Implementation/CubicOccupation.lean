/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTailBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a nonvanishing well coefficient to the full energy accuracy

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

/-- A central interval carries positive Gaussian mass at every curvature. -/
theorem central_area (γ : ℝ) : 0 < areaTo γ 1-areaTo γ (-1) := by
  obtain ⟨z,_,h⟩ := exists_hasDerivAt_eq_slope (areaTo γ) (fun z => exp (-γ*z^2))
    (by norm_num : (-1:ℝ) < 1)
    (fun _ _ => (area_derivative _ _).continuousAt.continuousWithinAt)
    (fun _ _ => area_derivative _ _)
  rw [← (eq_div_iff (by norm_num : (1:ℝ)- -1 ≠ 0)).mp h]
  positivity

/-- Every fixed central cutoff retains a positive fraction when the
limiting coefficient is nonzero. -/
theorem ProfileAt.positive (hx : ProfileAt U a γ α X) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (he : α ≠ 0) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in U, d ≤ retained a r n (X n) := by
  have ht := hx.block hx hU ha zero_lt_one
  have hp := mul_pos (mul_self_pos.mpr he) (central_area γ)
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hp)),
    (cells_near ha zero_lt_one hr).filter_mono hU] with n hn hi
  have hs : cells n a 1 ⊆ range (n+1) :=
    fun i h => mem_range.mpr (Nat.lt_succ_of_le (hi i h).1)
  apply hn.le.trans
  unfold retained portion pairing
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i h
  rw [mask,bump_full hr (hi _ h).2.le,one_mul,sq]

/-- Absolute energy error at a fixed oriented well. -/
def Accurate (U : Ultrafilter ℕ) (q : ℕ) (t a b : ℝ) (S A : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, |A n-guess q n t a b (S n)| ≤ C*step n^2

/-- A nonzero coefficient forces second-order accuracy at that well. -/
theorem Branch.accurate (h : Branch U q t κ S A X) (hw : Wing q t a b)
    (hx : ProfileAt U a γ α X) (he : α ≠ 0) :
    Accurate U q t a b S A := by
  obtain ⟨r,hr⟩ := hw.window
  obtain ⟨d,hd,hp⟩ := hx.positive h.large hw.start he hr.pos
  obtain ⟨C,hc,hg⟩ := h.controls hw hr
  refine ⟨C/d,div_pos hc hd,?_⟩
  filter_upwards [hp,hg] with n hn hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans hm.1

/-- Transfer between the low levels when their mutual difference is
at most a squared mesh. -/
theorem Accurate.transfer (h : Accurate U q t a b S A)
    (he : ∀ᶠ n in U, |A n-B n| ≤ step n^2) : Accurate U q t a b S B := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,he] with n hn hm
  rw [abs_sub_comm] at hm
  exact (abs_sub_le _ (A n) _).trans (by linarith only [hn,hm])

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
