/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The lattice in square-root coordinates around an interior well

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

/-- Signed coordinate on the local scale. -/
def zoom (n : ℕ) (a : ℝ) (i : ℕ) := (position n i-a)/widthAt n

/-- Scale of the amplitude of a normalized state in the well. -/
def unitAt (n : ℕ) := √(widthAt n)

/-- The amplitude normalization is nonzero. -/
theorem unit_pos (hn : 0 < n) : 0 < unitAt n := sqrt_pos.mpr (width_pos hn)

/-- Each squared amplitude is weighted by one mesh on the expanded grid. -/
theorem unit_sq (n : ℕ) : unitAt n^2 = widthAt n := sq_sqrt (sqrt_nonneg _)

/-- The coordinate scale also gives the integration step. -/
theorem zoom_step (hn : 0 < n) (a : ℝ) (i : ℕ) :
    zoom n a (i+1) = zoom n a i+widthAt n := by
  apply sub_eq_iff_eq_add'.mp
  rw [zoom,zoom,← sub_div,sub_sub_sub_cancel_right,next_spacing,
    div_eq_iff (width_pos hn).ne',← sq,width_sq]

/-- Exact inverse change of variables. -/
theorem unzoom (hn : 0 < n) (a : ℝ) (i : ℕ) :
    position n i-a = widthAt n*zoom n a i :=
  (mul_div_cancel₀ _ (width_pos hn).ne').symm

/-- Distance in the physical coordinate. -/
theorem zoom_abs (hn : 0 < n) (a : ℝ) (i : ℕ) :
    |position n i-a| = widthAt n*|zoom n a i| := by
  rw [unzoom hn,abs_mul,abs_of_pos (width_pos hn)]

/-- The expanded coordinate of an arbitrary point rounded down to the grid. -/
theorem zoom_floor (hn : 0 < n) (hx : 0 ≤ x) (a : ℝ) :
    |zoom n a (grid x n)-(x-a)/widthAt n| ≤ widthAt n := by
  rw [zoom,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (width_pos hn),
    div_le_iff₀ (width_pos hn),← sq,width_sq]
  exact (Prefactor.adjacent_error hn hx).1

/-- The nearest lower mesh point converges to any target on the zoomed scale. -/
theorem zoom_target (hl : l ≤ atTop) (ha : 0 < a) (x : ℝ) :
    Tendsto (fun n => zoom n a (grid (a+widthAt n*x) n)) l (𝓝 x) := by
  have h : Tendsto (fun n => a+widthAt n*x) l (𝓝 a) := by
    simpa using ((width_limit.mono_left hl).mul_const x).const_add a
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl,h.eventually (lt_mem_nhds ha),
    (width_limit.mono_left hl).eventually (gt_mem_nhds hε)] with n hn hp hd
  have he := zoom_floor hn hp.le a
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (width_pos hn).ne'] at he
  rw [Real.dist_eq]
  exact he.trans_lt hd

/-- The center mesh point is at vanishing zoomed distance. -/
theorem zoom_center (hl : l ≤ atTop) (ha : 0 < a) :
    Tendsto (fun n => zoom n a (grid a n)) l (𝓝 0) := by
  simpa using zoom_target hl ha 0

/-- All fixed local coordinates concentrate at the same physical point. -/
theorem zoom_position (hl : l ≤ atTop)
    (hz : Tendsto (fun n => zoom n a (I n)) l (𝓝 z)) :
    Tendsto (fun n => position n (I n)) l (𝓝 a) := by
  have ht := ((width_limit.mono_left hl).mul hz).add_const a
  rw [zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono hl] with n hn
  rw [← unzoom hn,sub_add_cancel]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
