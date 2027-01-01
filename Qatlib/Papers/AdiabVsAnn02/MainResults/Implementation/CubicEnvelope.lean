/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicSplice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute barrier for a signed superposition of two local modes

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

/-- Error of the normalized superposition. -/
def difference (n : ℕ) (α β : ℝ) (f u v : ℕ → ℝ) (i : ℕ) :=
  f i/unitAt n-(α*u i+β*v i)

/-- Positive envelope with enough constant slack to absorb both cuts. -/
def cover (n : ℕ) (G₀ ε : ℝ) (w z : ℕ → ℝ) (i : ℕ) :=
  ε*(w i+z i)+3*step n*exp (-(n*G₀))

private theorem difference_row {u v : ℕ → ℝ} (hf : State q n s E f)
    (hi : i ≤ n) (α β : ℝ) :
    residual q n s E (difference n α β f u v) i =
      -(α*residual q n s E u i+β*residual q n s E v i) := by
  have h := hf.exact hi
  unfold residual applyRow difference
  unfold residual applyRow at h
  linear_combination h/unitAt n

private theorem cover_row (q n : ℕ) (s E G₀ ε : ℝ) (w z : ℕ → ℝ) (i : ℕ) :
    residual q n s E (cover n G₀ ε w z) i =
      ε*residual q n s E w i+ε*residual q n s E z i+
        3*step n*exp (-(n*G₀))*(floorAt q n s i-E) := by
  unfold residual applyRow cover floorAt
  ring

/-- Comparison for a signed eigenfunction on a whole interval. -/
theorem compare_both {u v z : ℕ → ℝ} (hf : State q n s E f) (hs : s ≤ 1) (hn : 0 < n)
    (hj : j ≤ n)
    (hl : |difference n α β f u v i| ≤ cover n G₀ ε w z i)
    (hr : |difference n α β f u v j| ≤ cover n G₀ ε w z j)
    (he : ∀ m, i < m → m < j → E+step n ≤ floorAt q n s m ∧
      |α*residual q n s E u m| ≤ ε*residual q n s E w m+toll n G₀ ∧
      |β*residual q n s E v m| ≤ ε*residual q n s E z m+toll n G₀)
    (hi : i ≤ k) (hk : k ≤ j) :
    |difference n α β f u v k| ≤ cover n G₀ ε w z k := by
  refine absolute_barrier (q := q) (n := n) (E := E) hs hl hr ?_ hi hk
  intro m hm hm'
  obtain ⟨ha,hb,hc⟩ := he m hm hm'
  have hp := step_pos hn
  refine ⟨(le_add_of_nonneg_right hp.le).trans ha,?_⟩
  rw [difference_row hf (hm'.le.trans hj),abs_neg,cover_row]
  have hu := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ha)
    (by positivity : 0 ≤ 3*step n*exp (-(n*G₀)))
  have ht : 0 < step n^2*exp (-(n*G₀)) := by positivity
  unfold toll at hb hc
  apply lt_of_le_of_lt (abs_add_le _ _)
  linarith only [hb,hc,ht,hu]

/-- Simplified endpoint check when the wave from the remote well is zero. -/
theorem cover_left {u v z : ℕ → ℝ}
    (hu : v i = 0) (hz : z i = 0)
    (hh : |f i/unitAt n-α*u i| ≤ ε*w i) :
    |difference n α β f u v i| ≤ cover n G₀ ε w z i := by
  rw [difference,cover,hu,hz,mul_zero,add_zero,add_zero]
  exact hh.trans (le_add_of_nonneg_right (by unfold step; positivity))

/-- Endpoint check with the two modes exchanged. -/
theorem cover_right {u v z : ℕ → ℝ}
    (hu : u i = 0) (hz : w i = 0)
    (hh : |f i/unitAt n-β*v i| ≤ ε*z i) :
    |difference n α β f u v i| ≤ cover n G₀ ε w z i := by
  rw [difference,cover,hu,hz,mul_zero,zero_add,zero_add]
  exact hh.trans (le_add_of_nonneg_right (by unfold step; positivity))

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
