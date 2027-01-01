/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Uniform grid on both original angle intervals

The mesh may be chosen before observing any samples. Keep endpoints
on both intervals and count all grid indices, independent of any
coincidences of the resulting unitaries.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

namespace Optimization

variable {N : ℕ}

/-- The 2p integer grid coordinates, each from zero through N. -/
abbrev Grid (p N : ℕ) := (Fin p → Fin (N+1)) × (Fin p → Fin (N+1))

/-- Number of pairs of angle vectors examined by exhaustive search. -/
theorem grid_count : Fintype.card (Grid p N) = (N+1)^(2*p) := by
  rw [two_mul,pow_add]
  simp [Grid]

/-- The i-th point of the uniform subdivision of [0,w]. -/
def point (w : ℝ) (i : Fin (N+1)) := w * i.val / N

/-- Mixers range over [0,π], cost phases over [0,2π]. -/
def angles (g : Grid p N) : Angles p :=
  (fun i => point Real.pi (g.1 i),fun i => point (2*Real.pi) (g.2 i))

/-- Every trial uses allowed angles. -/
theorem point_mem (hN : 0 < N) {w : ℝ} (hw : 0 ≤ w) (i : Fin (N+1)) :
    point w i ∈ Set.Icc 0 w := by
  have hn : 0 < (N:ℝ) := by positivity
  have hi : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨by unfold point; positivity,
    (div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hi hw)⟩

/-- Both vectors of every grid index are admissible simultaneously. -/
theorem angles_mem (hN : 0 < N) (g : Grid p N) : angles g ∈ box p :=
  ⟨⟨fun i => (point_mem hN Real.pi_pos.le (g.1 i)).1,
    fun i => (point_mem hN (by positivity : 0 ≤ 2*Real.pi) (g.2 i)).1⟩,
    fun i => (point_mem hN Real.pi_pos.le (g.1 i)).2,
    fun i => (point_mem hN (by positivity : 0 ≤ 2*Real.pi) (g.2 i)).2⟩

/-- Rounding down loses at most one mesh width, even at the endpoints. -/
theorem point_close (hN : 0 < N) {w x : ℝ} (hw : 0 < w)
    (hx : x ∈ Set.Icc 0 w) :
    ∃ i : Fin (N+1), |x - point w i| ≤ w/N := by
  have hn : 0 < (N:ℝ) := by positivity
  let b := x * N / w
  let j := ⌊b⌋₊
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hx.1 hn.le) hw.le
  have hl : (j:ℝ) ≤ b := Nat.floor_le hb
  have hu : b < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : b ≤ N := (div_le_iff₀ hw).mpr
    ((mul_le_mul_of_nonneg_right hx.2 hn.le).trans_eq (mul_comm _ _))
  have hj : j ≤ N := by exact_mod_cast hl.trans he
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  have h₁ := (le_div_iff₀ hw).mp hl
  have h₂ := (div_lt_iff₀ hw).mp hu
  change |x - w * j / N| ≤ w/N
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by nlinarith only [h₁])))]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hn]
  nlinarith only [h₂]

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
