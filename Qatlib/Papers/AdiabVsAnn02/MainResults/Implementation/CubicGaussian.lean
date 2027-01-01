/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicZoom
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gaussian limit at every bounded local coordinate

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

/-- Local curvature in the physical weight coordinate. -/
def curvatureAt (q : ℕ) (t a b : ℝ) := deriv (pitch q t a b) a

/-- Ground profile with value one at its center. -/
def bell (γ z : ℝ) := exp (-(z^2*γ/2))

/-- The compact box contains every point sufficiently close to the center. -/
theorem Window.near (hr : Window a b r) (h : Tendsto S l (𝓝 a)) :
    ∀ᶠ n in l, S n ∈ box a r := by
  have hp := hr.pos
  exact h.eventually (Icc_mem_nhds (by linarith only [hp] : a-4*r < a)
    (by linarith only [hp] : a < a+4*r))

/-- Local quadratic action with a uniform explicit cubic remainder. -/
theorem Wing.expanded (hw : Wing q t a b) (hr : Window a b r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ i : ℕ, position n i ∈ box a r →
      |(n:ℝ)*path q t a b (position n i)-zoom n a i^2*curvatureAt q t a b/2| ≤
        C*widthAt n*|zoom n a i|^3 := by
  obtain ⟨C,hc,h⟩ := hw.action_error hr.zone
  have hp := hr.pos
  have ha : a ∈ box a r := mem_box.mpr (by rw [sub_self,abs_zero]; positivity)
  refine ⟨C,hc,?_⟩
  intro n hn i hi
  have he := h a ha _ hi
  rw [path_zero,pitch_zero,mul_zero,sub_zero,sub_zero,zoom_abs hn,unzoom hn] at he
  have hz : (n:ℝ)*widthAt n^2 = 1 := by rw [width_sq,size_step hn]
  have hs := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),mul_sub,
    show (n:ℝ)*((widthAt n*zoom n a i)^2*deriv (pitch q t a b) a/2) =
      zoom n a i^2*curvatureAt q t a b/2 by
        unfold curvatureAt
        linear_combination zoom n a i^2*deriv (pitch q t a b) a/2*hz] at hs
  exact hs.trans_eq (by linear_combination C*widthAt n*|zoom n a i|^3*hz)

/-- The phase limit follows without replacing the rounded weight by a
continuously variable lattice coordinate. -/
theorem Wing.quadratic_limit (hw : Wing q t a b) (hl : l ≤ atTop)
    (hz : Tendsto (fun n => zoom n a (I n)) l (𝓝 z)) :
    Tendsto (fun n : ℕ => (n:ℝ)*path q t a b (position n (I n))) l
      (𝓝 (z^2*curvatureAt q t a b/2)) := by
  obtain ⟨r,hr⟩ := hw.window
  obtain ⟨C,_,h⟩ := hw.expanded hr
  have h₁ := ((hz.pow 2).mul_const (curvatureAt q t a b)).div_const 2
  have h₂ := ((width_limit.mono_left hl).const_mul C).mul (hz.abs.pow 3)
  rw [mul_zero,zero_mul] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h₁.sub h₂) (by simpa using h₁.add h₂)
  all_goals
    filter_upwards [(eventually_ge_atTop 1).filter_mono hl,
      hr.near (zoom_position hl hz)] with n hn he
    obtain ⟨hf,hg⟩ := abs_le.mp (h n hn _ he)
    linarith only [hf,hg]

/-- Moving detunings and vanishing tilts leave the limiting profile unchanged. -/
theorem Wing.gaussian (hw : Wing q t a b) (hl : l ≤ atTop)
    (hk : Tendsto S l (𝓝 κ)) (ht : Tendsto T l (𝓝 ζ))
    (hz : Tendsto (fun n => zoom n a (I n)) l (𝓝 z)) :
    Tendsto (fun n => sample q n t a b (S n) (T n) (I n)) l
      (𝓝 (bell (curvatureAt q t a b) z)) := by
  have hx := zoom_position hl hz
  have hg := (hw.gain_cont hw.center κ).tendsto.comp (hx.prodMk_nhds hk)
  have he := (((hw.quadratic_limit hl hz).neg.add hg).add (ht.mul (hx.sub_const a))).rexp
  simp only [gain_zero,add_zero,sub_self,mul_zero,Function.comp_def] at he
  simpa only [sample,wave,neg_mul,bell] using! he

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
