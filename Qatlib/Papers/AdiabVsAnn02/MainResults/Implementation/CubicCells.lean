/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compact local coordinates and their moving finite lattice intervals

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

/-- The expanded coordinate preserves the ordering of sites. -/
theorem zoom_strict (hn : 0 < n) (a : ℝ) : StrictMono (zoom n a) :=
  strictMono_nat_of_lt_succ fun i => by rw [zoom_step hn]; exact lt_add_of_pos_right _ (width_pos hn)

/-- The lattice site just below local coordinate z. -/
def indexAt (n : ℕ) (a z : ℝ) := grid (a+widthAt n*z) n

/-- A block with a fixed macroscopic size on the expanded scale. -/
def cells (n : ℕ) (a R : ℝ) := Ico (indexAt n a (-R)) (indexAt n a R)

/-- Total length of a block of cells. -/
theorem zoom_length (hn : 0 < n) (a : ℝ) (hij : i ≤ j) :
    ((Ico i j).card:ℝ)*widthAt n = zoom n a j-zoom n a i := by
  have ht := sum_Ico_sub (zoom n a) hij
  simp only [zoom_step hn,add_sub_cancel_left,sum_const,nsmul_eq_mul] at ht
  exact ht

/-- For large n the block is ordered and strictly interior. -/
theorem cells_inside (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R) :
    ∀ᶠ n in atTop, indexAt n a (-R) < indexAt n a R ∧ indexAt n a R < n := by
  have h₁ := zoom_target le_rfl ha.1 (-R)
  have h₂ := zoom_target le_rfl ha.1 R
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_lt h₂ (neg_lt_self hr),
    interior_right le_rfl ha.2 (zoom_position le_rfl h₂)] with n hn he ht
  exact ⟨(zoom_strict hn a).lt_iff_lt.mp he,ht⟩

/-- Total mesh length tends to twice the prescribed radius. -/
theorem cells_length (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R) :
    Tendsto (fun n => ((cells n a R).card:ℝ)*widthAt n) atTop (𝓝 (2*R)) := by
  have h := (zoom_target le_rfl ha.1 R).sub (zoom_target le_rfl ha.1 (-R))
  rw [show R - -R = 2*R by ring] at h
  apply h.congr'
  filter_upwards [cells_inside ha hr,eventually_ge_atTop 1] with n hin hn
  exact (zoom_length hn a hin.1.le).symm

/-- Interior cells stay within a slightly larger radius. Points omitted
from the block are at least half a radius away from the center. -/
theorem cells_range (ha : 0 < a) (hr : 0 < R) :
    ∀ᶠ n in atTop, (∀ i ∈ cells n a R, |zoom n a i| ≤ R+1) ∧
      ∀ i, i ∉ cells n a R → R/2 ≤ |zoom n a i| := by
  have h₁ := zoom_target le_rfl ha (-R)
  have h₂ := zoom_target le_rfl ha R
  filter_upwards [eventually_ge_atTop 1,
    h₁.eventually (lt_mem_nhds (by linarith only : -(R+1) < -R)),
    h₁.eventually (gt_mem_nhds (by linarith only [hr] : -R < -(R/2))),
    h₂.eventually (lt_mem_nhds (half_lt_self hr)),
    h₂.eventually (gt_mem_nhds (by linarith only : R < R+1))] with n hn hl hl' hu hu'
  have hm := (zoom_strict hn a).monotone
  constructor
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_Ico.mp hi
    exact abs_le.mpr ⟨hl.le.trans (hm hi),(hm hj.le).trans hu'.le⟩
  intro i hi
  by_cases he : indexAt n a (-R) ≤ i
  · have hg : indexAt n a R ≤ i := le_of_not_gt fun h => hi (mem_Ico.mpr ⟨he,h⟩)
    exact hu.le.trans ((hm hg).trans (le_abs_self _))
  have hg := (hm (not_le.mp he).le).trans hl'.le
  exact (le_neg.mpr hg).trans (neg_le_abs _)

/-- A statement proved at every converging choice holds throughout a
fixed bounded block along the same ultrafilter. -/
theorem uniform_zoom {A : ℕ → ℕ → Prop}
    (h : ∀ I : ℕ → ℕ, ∀ z : ℝ, |z| ≤ R →
      Tendsto (fun n => zoom n a (I n)) U (𝓝 z) → ∀ᶠ n in U, A n (I n)) :
    ∀ᶠ n in U, ∀ i, |zoom n a i| ≤ R → A n i := by
  apply all_choices
  intro I
  apply Ultrafilter.eventually_imp.mpr
  intro hi
  obtain ⟨z,hz,he⟩ := compact_limit
    (S := fun n => zoom n a (I n)) (hi.mono fun _ h => abs_le.mp h)
  exact h I z (abs_le.mpr hz) he

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
