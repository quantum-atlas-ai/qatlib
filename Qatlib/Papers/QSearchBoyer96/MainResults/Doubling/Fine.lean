/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A timeout independent of the solution count and a fine grid for analysis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Rate parameter in the counting problem, defined also for t=0. -/
def scale (N t : ℕ) := sqrt N / sqrt t

/-- A power-of-two grid index covering a real-valued target size. -/
def level (x : ℝ) := Nat.clog 2 (max 2 ⌈x⌉₊) - 1

theorem grid_level (x : ℝ) : adaptiveGrid (level x) = dyadic x := by
  have h : 0 < Nat.clog 2 (max 2 ⌈x⌉₊) := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    have hh := two_le x
    rw [dyadic,hz] at hh
    norm_num at hh
  rw [adaptiveGrid,level,Nat.sub_add_cancel h]
  rfl

/-- A grid fine enough to trigger on a good measurement. Its dependence
on the unknown t is used only in the probability and cost analysis. -/
def fine (N t k : ℕ) := level (8*(k:ℝ)^2 * scale N t)

/-- A deterministic number of stages, computed from N and k alone. -/
def cap (N k : ℕ) := fine N 1 k + 1

/-- Every positive count has its fine grid inside the run. -/
theorem covered (N k : ℕ) (ht : 0 < t) : fine N t k < cap N k := by
  unfold cap
  apply Nat.lt_succ_of_le
  unfold fine level
  apply Nat.sub_le_sub_right
  apply Nat.clog_mono_right
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  unfold scale
  gcongr
  exact ht

/-- The fine grid is within a factor of two of its target. -/
theorem fine_grid (ht : 0 < t) (hn : t ≤ N) (hk : 0 < k) :
    8*(k:ℝ)^2 * scale N t ≤ adaptiveGrid (fine N t k) ∧
      (adaptiveGrid (fine N t k):ℝ) < 16*(k:ℝ)^2 * scale N t := by
  have hs : 1 ≤ scale N t := by
    rw [scale,le_div_iff₀ (by positivity),one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hp : 1 ≤ (k:ℝ)^2 := by
    have hu : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  rw [fine,grid_level]
  exact ⟨covers _, (dyadic_lt (by nlinarith : 2 ≤ 8*(k:ℝ)^2 * scale N t)).trans_eq
    (by ring)⟩

/-- At this index the scaled signal lies between the two explicit bounds. -/
theorem fine_signal (ht : 0 < t) (hn : t ≤ N) (hk : 0 < k) :
    8*(k:ℝ)^2 ≤ signal N t (adaptiveGrid (fine N t k)) ∧
      signal N t (adaptiveGrid (fine N t k)) < 16*(k:ℝ)^2 := by
  have hN : 0 < N := ht.trans_le hn
  obtain ⟨hl,hu⟩ := fine_grid ht hn hk
  unfold signal
  unfold scale at hl hu
  constructor
  · field_simp at hl ⊢
    exact hl
  · field_simp at hu ⊢
    exact hu

/-- Advancing by j calls multiplies the signal by exactly 2^j. -/
theorem grow (N t i j : ℕ) : signal N t (adaptiveGrid (i+j)) =
    (2:ℝ)^j * signal N t (adaptiveGrid i) := by
  rw [signal,signal,adaptiveGrid,adaptiveGrid,show i+j+1=j+(i+1) by omega,
    pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
