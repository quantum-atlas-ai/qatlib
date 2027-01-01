/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low states along a converging sequence of rescaled transition times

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

/-- Subsequences are handled by an arbitrary ultrafilter tending to infinity.
The energies A and eigenfunctions X can be those of either low level. -/
structure Branch (U : Ultrafilter ℕ) (q : ℕ) (t κ : ℝ) (S A : ℕ → ℝ)
    (X : ℕ → ℕ → ℝ) : Prop where
  large : (U : Filter ℕ) ≤ atTop
  shift : Tendsto S U (𝓝 κ)
  low : ∀ᶠ n in U, LowState q n (whenAt n t (S n)) (A n) (X n)

/-- Uniform bound on rescaled time along the branch. -/
theorem Branch.bound (h : Branch U q t κ S A X) : ∀ᶠ n in U, |S n| ≤ |κ|+1 :=
  (h.shift.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono
    fun _ hn => hn.le

/-- Both state estimates have one constant along the whole subsequence. -/
theorem Branch.controls (h : Branch U q t κ S A X) (hw : Wing q t a b) (hr : Window a b r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U,
      |A n-guess q n t a b (S n)| * retained a r n (X n) ≤ C*step n^2 ∧
      variation n (whenAt n t (S n)) (sample q n t a b (S n) 0) (mask a r n) (X n)
        ≤ C*step n^2 := by
  obtain ⟨C,hc,he⟩ := hw.control hr (|κ|+1)
  refine ⟨C,hc,?_⟩
  filter_upwards [h.bound,h.low,he.filter_mono h.large] with n hn hf hu
  have hh := hu _ hn _ _ hf
  exact ⟨(le_add_of_nonneg_right (variation_nonneg n hf.time.2.le
    (sample_pos q n t a b (S n) 0) (mask a r n) (X n))).trans hh,
    (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _)
      (hf.toState.retained_bounds a r).1)).trans hh⟩

/-- The second moment estimate also passes to the branch. -/
theorem Branch.moment (h : Branch U q t κ S A X) (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in U,
      TunnelingRate.moment (weight θ) (weight φ) n (X n) ≤ R*step n := by
  obtain ⟨R,hr,he⟩ := moment_bound hw hq (by positivity : 0 < |κ|+1)
  refine ⟨R,hr,?_⟩
  filter_upwards [h.bound,h.low,he.filter_mono h.large] with n hn hf hu
  exact hu _ hn _ _ hf

/-- A lattice coefficient in the profile product has a positive lower
bound throughout every bounded window of expanded coordinates. -/
theorem Branch.local_links (h : Branch U q t κ S A X) (hw : Wing q t a b) (R : ℝ)
    (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in U, ∀ i, |zoom n a i| ≤ R →
      i < n ∧ mask a r n i = 1 ∧ d ≤ sample q n t a b (S n) 0 i ∧
      d ≤ nextBond n i (whenAt n t (S n)) := by
  let γ := curvatureAt q t a b
  have hg : 0 < γ := hw.curvature
  have hb := bond_pos hw.time.2 hw.start
  let d := min (bell γ R) (bond t a)/2
  have hd : 0 < d := half_pos (lt_min (exp_pos _) hb)
  refine ⟨d,hd,uniform_zoom ?_⟩
  intro I z hz he
  have hx := zoom_position h.large he
  have h₁ : d < bell γ z := by
    apply lt_of_lt_of_le (half_lt_self (lt_min (exp_pos _) hb)) ((min_le_left _ _).trans ?_)
    unfold bell
    rw [exp_le_exp]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hu
    linarith only [mul_le_mul_of_nonneg_right hu hg.le]
  have h₂ : d < bond t a := lt_of_lt_of_le
    (half_lt_self (lt_min (exp_pos _) hb)) (min_le_right _ _)
  have hs := hw.gaussian h.large h.shift (tendsto_const_nhds (x := (0:ℝ))) he
  have ht := next_limit h.large (when_limit h.large h.shift t) hx
  have hu := (hx.sub_const a).abs
  rw [sub_self,abs_zero] at hu
  filter_upwards [interior_right h.large hw.start.2 hx,
    hu.eventually (gt_mem_nhds hr),hs.eventually (lt_mem_nhds h₁),
    ht.eventually (lt_mem_nhds h₂)] with n hn hv ha hc
  exact ⟨hn,bump_full hr hv.le,ha.le,hc.le⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
