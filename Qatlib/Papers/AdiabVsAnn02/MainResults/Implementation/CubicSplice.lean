/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicDominance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform comparison for a wave with a hard cutoff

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
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}

private theorem active_row (h : Reach q t a b σ d G₀) (hn : 0 < n) (hi : 0 < i)
    (hx : widthAt n ≤ σ*(position n i-a)) (hd : σ*(position n i-d) ≤ -step n) :
    Within (Set.uIcc a d) n i ∧ ∀ κ D s E,
      residual q n s E (capped q n t a b σ d κ D) i =
        residual q n s E (sample q n t a b κ (σ*D*widthAt n)) i := by
  have hh : step n ≤ widthAt n := by
    have hu : widthAt n ≤ 1 := sqrt_le_one.mpr (step_le_one hn)
    exact (width_sq n).symm.trans_le (by
      rw [sq]; exact mul_le_of_le_one_right (width_pos hn).le hu)
  have hk (j : ℕ) (hj : |position n j-position n i| ≤ step n) :
      position n j ∈ Set.uIcc a d ∧ σ*(position n j-d) ≤ 0 := by
    have hs : |σ| = 1 := by rcases h.sign with rfl|rfl <;> simp
    have hl : |σ*(position n j-position n i)| ≤ step n := by rw [abs_mul,hs,one_mul]; exact hj
    obtain ⟨h₁,h₂⟩ := abs_le.mp hl
    have he : σ*(position n j-d) ≤ 0 := by linarith only [h₂,hd]
    exact ⟨h.between (by linarith only [hh,hx,h₁]) he,he⟩
  have hp := step_pos hn
  have h₁ := hk (i-1) (by rw [prev_spacing n hi,abs_neg,abs_of_pos hp])
  have h₂ := hk i (by rw [sub_self,abs_zero]; exact hp.le)
  have h₃ := hk (i+1) (by rw [next_spacing,abs_of_pos hp])
  refine ⟨⟨hi,h₁.1,h₂.1,h₃.1⟩,?_⟩
  intro κ D s E
  simp only [residual,applyRow,capped,ite_eq_left h₁.2,ite_eq_left h₂.2,ite_eq_left h₃.2]

/-- The comparison can be extended across the cut and through the remaining
part of the chain at the price of one exponentially small tolerance. -/
theorem Reach.comparison (h : Reach q t a b σ d G₀) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) (he : Accurate U q t a b S A) (α : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in U, ∀ i, 0 < i ∧ i < n ∧ widthAt n ≤ σ*(position n i-a) →
      |α*residual q n (whenAt n t (S n)) (A n) (capped q n t a b σ d (S n) 0) i| ≤
        ε*residual q n (whenAt n t (S n)) (A n)
          (capped q n t a b σ d (S n) D) i+toll n G₀ := by
  obtain ⟨D,hd,ht⟩ := h.dominate hU hk he α hε
  refine ⟨D,hd,?_⟩
  apply all_choices
  intro I
  apply Ultrafilter.eventually_imp.mpr
  intro hi
  obtain ⟨x,_,hx⟩ := site_limit hU (I := I) (hi.mono fun _ hn => hn.2.1.le)
  rcases le_or_gt 0 (σ*(x-d)) with ho|ho
  · exact h.off_compare hU hk (he.limit hU hk) D α ε
      (hi.mono fun _ hn => ⟨hn.1,hn.2.1⟩) hx ho
  have hf := (step_limit.mono_left hU).neg
  rw [neg_zero] at hf
  have ha := ((hx.sub_const d).const_mul σ).eventually_lt hf ho
  filter_upwards [ht,hi,ha,(eventually_ge_atTop 1).filter_mono hU] with n hm hn hu hg
  obtain ⟨hw,hc⟩ := active_row h hg hn.1 hn.2.2 hu.le
  rw [hc,hc,mul_zero,zero_mul]
  exact (hm _ hw hn.2.2).trans (le_add_of_nonneg_right (by unfold toll; positivity))

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
