/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicCorridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boundary data at the two moving ends of the comparison interval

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

/-- The comparison wave from one well is zero near the opposite one. -/
theorem Reach.remote (h : Reach q t a b σ d G₀)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 b)) (S : ℕ → ℝ) (D : ℝ) :
    ∀ᶠ n in l, capped q n t a b σ d (S n) D (I n) = 0 := by
  filter_upwards [((hx.sub_const d).const_mul σ).eventually (lt_mem_nhds h.past)] with n hn
  rw [capped,ite_eq_right hn.not_ge]

/-- Every finite tilt has the same local Gaussian limit before the cutoff. -/
theorem Reach.from_center (h : Reach q t a b σ d G₀) (hl : l ≤ atTop)
    (hk : Tendsto S l (𝓝 κ)) (D : ℝ)
    (hz : Tendsto (fun n => zoom n a (I n)) l (𝓝 z)) :
    Tendsto (fun n => capped q n t a b σ d (S n) D (I n)) l
      (𝓝 (bell (curvatureAt q t a b) z)) := by
  have ht : σ*(a-d) < 0 := by linarith only [h.ahead]
  have hx := zoom_position hl hz
  have hh := (width_limit.mono_left hl).const_mul (σ*D)
  apply (h.gaussian hl hk hh hz).congr'
  filter_upwards [((hx.sub_const d).const_mul σ).eventually (gt_mem_nhds ht)] with n hn
  rw [capped,ite_eq_left hn.le]

/-- These data suffice for comparison even if the central amplitude is zero. -/
theorem Reach.anchor (h : Reach q t a b σ d G₀) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) (hp : AtWell U q t a b α X)
    (hz : Tendsto (fun n => zoom n a (I n)) U (𝓝 z)) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ n in U, |X n (I n)/unitAt n-α*capped q n t a b σ d (S n) 0 (I n)| ≤
      ε*capped q n t a b σ d (S n) D (I n) := by
  have hl := ((hp I z hz).sub ((h.from_center hU hk 0 hz).const_mul α)).abs
  rw [sub_self,abs_zero] at hl
  have hr := (h.from_center hU hk D hz).const_mul ε
  exact (hl.eventually_lt hr (mul_pos he (exp_pos _))).mono fun _ h => h.le

/-- A moving site in the open barrier is eventually strictly between both anchors. -/
theorem CutAt.enclosed (hi : CutAt U a b I) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ∀ᶠ n in U, startAt n a R < I n ∧ I n < endAt n b R := by
  obtain ⟨c,hc,h⟩ := hi
  have hl := zoom_position hU (zoom_target hU ha (R+1))
  have hr := zoom_position hU (zoom_target hU hb (-(R+1)))
  exact (order_limit hl h hc.1).and (order_limit h hr hc.2)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
