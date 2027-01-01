/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The enlarged row defect vanishes at and beyond the cap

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

/-- Continuity in the rescaled time is a consequence of the exact
affine dependence of the first-order energy. -/
theorem one_limit (q : ℕ) (t a b : ℝ) (hk : Tendsto S l (𝓝 κ)) :
    Tendsto (fun n => orderOne q t a b (S n)) l (𝓝 (orderOne q t a b κ)) := by
  rw [order_affine q t a b κ]
  exact ((hk.mul_const (Prefactor.drift q a)).const_add _).congr'
    (Eventually.of_forall fun n => (order_affine q t a b (S n)).symm)

/-- Any matching energy tends to the common scalar bottom. -/
theorem Accurate.limit (h : Accurate U q t a b S A) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) : Tendsto A U (𝓝 (bottom q t)) := by
  obtain ⟨C,_,hc⟩ := h
  have ht := step_limit.mono_left hU
  have hg := (ht.mul (one_limit q t a b hk)).const_add (bottom q t)
  have he := (ht.pow 2).const_mul C
  rw [zero_mul,add_zero] at hg
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg.sub he)
    (by simpa using hg.add he)
  all_goals
    filter_upwards [hc] with n hn
    unfold guess at hn
    obtain ⟨h₁,h₂⟩ := abs_le.mp hn
    linarith only [h₁,h₂]

/-- A site with a left neighbor retains the same physical limit when
moved one step to the left, also at limiting weight zero. -/
theorem earlier (hl : l ≤ atTop) (hi : ∀ᶠ n in l, 0 < I n)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 x)) :
    Tendsto (fun n => position n (I n-1)) l (𝓝 x) := by
  have ht := hx.sub (step_limit.mono_left hl)
  rw [sub_zero] at ht
  exact ht.congr' (hi.mono fun n hn => by linarith only [prev_spacing n hn])

/-- The indicator of the cap may jump between adjacent grid positions.
The estimate uses only vanishing of the three enlarged samples. -/
theorem Reach.off_defect (h : Reach q t a b σ d G₀) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) (he : Tendsto A U (𝓝 (bottom q t))) (D : ℝ)
    (hi : ∀ᶠ n in U, 0 < I n ∧ I n < n)
    (hx : Tendsto (fun n => position n (I n)) U (𝓝 x)) (hd : 0 ≤ σ*(x-d)) :
    Tendsto (fun n => enlarge n G₀*residual q n (whenAt n t (S n)) (A n)
      (capped q n t a b σ d (S n) D) (I n)) U (𝓝 0) := by
  have hs := when_limit hU hk t
  have hf := floor_limit q hU hs (hi.mono fun _ hu => hu.2.le) hx
  have h₁ := next_limit hU hs hx
  have h₂ := prev_limit hU hs hx
  have h₃ := h.off_end hU hk D hx hd
  have h₄ := h.off_end hU hk D (right_limit hU hx) hd
  have h₅ := h.off_end hU hk D (earlier hU (hi.mono fun _ hu => hu.1) hx) hd
  have hr := (((((hf.add h₁).add h₂).sub he).mul h₃).sub (h₁.mul h₄)).sub (h₂.mul h₅)
  simp only [mul_zero,sub_zero] at hr
  apply hr.congr'
  filter_upwards with n
  unfold residual applyRow floorAt
  ring

/-- A tolerance of one squared step at the central exponential scale
absorbs both cap defects at once. -/
theorem Reach.off_compare (h : Reach q t a b σ d G₀) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) (he : Tendsto A U (𝓝 (bottom q t))) (D α ε : ℝ)
    (hi : ∀ᶠ n in U, 0 < I n ∧ I n < n)
    (hx : Tendsto (fun n => position n (I n)) U (𝓝 x)) (hd : 0 ≤ σ*(x-d)) :
    ∀ᶠ n in U, |α*residual q n (whenAt n t (S n)) (A n)
      (capped q n t a b σ d (S n) 0) (I n)| ≤
      ε*residual q n (whenAt n t (S n)) (A n)
        (capped q n t a b σ d (S n) D) (I n)+toll n G₀ := by
  have hm := h.off_defect hU hk he 0 hi hx hd
  have hp := h.off_defect hU hk he D hi hx hd
  have ht := (hm.const_mul α).abs.sub (hp.const_mul ε)
  rw [mul_zero,mul_zero,abs_zero,sub_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    (eventually_ge_atTop 1).filter_mono hU] with n hn hu
  have hh : 0 < enlarge n G₀ := by unfold enlarge; positivity
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add,enlarge_toll hu,← abs_of_pos hh,← abs_mul,abs_of_pos hh,
    mul_left_comm (enlarge n G₀) α,mul_left_comm (enlarge n G₀) ε]
  linarith only [hn]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
