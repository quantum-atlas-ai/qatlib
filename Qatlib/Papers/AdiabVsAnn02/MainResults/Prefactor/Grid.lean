/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lattice core with moving endpoints and a fixed action median
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

variable {z : ℝ}

/-- Both endpoints of a single lattice step lie within one spacing of the target. -/
theorem grid_step (hn : 0 < n) (hu : 0 ≤ u) :
    position n (grid u n) ≤ u ∧ u ≤ position n (grid u n+1) := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold position grid
  rw [Nat.cast_succ,div_le_iff₀ hp,le_div_iff₀ hp]
  exact ⟨Nat.floor_le (mul_nonneg hu hp.le),(Nat.lt_floor_add_one _).le⟩

/-- The error incurred by taking the lower grid point. -/
theorem grid_error (hn : 0 < n) (hu : 0 ≤ u) :
    position n (grid u n) ∈ Set.Icc (u-1/n) u := by
  obtain ⟨h₁,h₂⟩ := grid_step hn hu
  rw [position_step] at h₂
  exact ⟨sub_le_iff_le_add.mpr h₂,h₁⟩

/-- Both sites on the selected edge have a controlled displacement. -/
theorem adjacent_error (hn : 0 < n) (hu : 0 ≤ u) :
    |position n (grid u n)-u| ≤ 1/n ∧ |position n (grid u n+1)-u| ≤ 1/n := by
  obtain ⟨h₁,h₂⟩ := grid_error hn hu
  rw [position_step,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [h₁,h₂,show 0 ≤ 1/(n:ℝ) by positivity]

/-- Endpoints of the finite barrier core. Their distances from the wells
are bracketed above and below by multiples of d. -/
def Corridor (n : ℕ) (a b z L d : ℝ) (i j : ℕ) :=
  j ≤ n ∧ i ≤ grid z n ∧ grid z n+1 ≤ j ∧
    a+2*L*d ≤ position n i ∧ position n j ≤ b-2*L*d ∧
    |position n i-a| ≤ (2*L+2)*d ∧ |position n j-b| ≤ (2*L+2)*d

/-- Every sufficiently separated median yields a pair of valid endpoints
by rounding two displaced weights to the grid. -/
theorem corridor (hc : Admissible a b c) (hL : 1 ≤ L) (h : Scale H n d)
    (h₁ : (2*L+3)*d ≤ z-a) (h₂ : (2*L+3)*d ≤ b-z) :
    ∃ i j, Corridor n a b z L d i j := by
  obtain ⟨hn,_,hd,_,hu,_⟩ := h
  obtain ⟨hc,ha,_,hb⟩ := hc
  have hp : 0 < n := by omega
  have h₀ : 0 < L*d := mul_pos (zero_lt_one.trans_le hL) hd
  have hz : 0 ≤ z := by linarith only [hc,ha,hd,h₀,h₁]
  let p := a+(2*L+1)*d
  let r := b-(2*L+1)*d
  obtain ⟨h₃,h₄⟩ := grid_error hp (show 0 ≤ p by unfold p; linarith only [ha,hc,hd,h₀])
  obtain ⟨h₅,h₆⟩ := grid_error hp (show 0 ≤ r by unfold r; linarith only [h₂,hd,hz])
  obtain ⟨h₇,h₈⟩ := grid_error hp hz
  have h₉ : position n n = 1 := by rw [position,div_self (by positivity)]
  refine ⟨grid p n,grid r n,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (position_strict hp).le_iff_le.mp
    rw [h₉]
    exact h₆.trans (by unfold r; linarith only [hb,hc,hd,h₀])
  · apply (position_strict hp).le_iff_le.mp
    exact h₄.trans (le_trans (by unfold p;linarith only [h₁,hu,hd]) h₇)
  · apply (position_strict hp).le_iff_le.mp
    rw [position_step]
    exact le_trans (by unfold r;linarith only [h₂,hu,h₈]) h₅
  · exact le_trans (by unfold p;linarith only [hu]) h₃
  · exact h₆.trans (by unfold r;linarith only [hd])
  · have he : p = a+(2*L+1)*d := rfl
    rw [abs_le]
    constructor <;> linarith only [he,h₃,h₄,hu,hd,h₀]
  have he : r = b-(2*L+1)*d := rfl
  rw [abs_le]
  constructor <;> linarith only [he,h₅,h₆,hu,hd,h₀]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
