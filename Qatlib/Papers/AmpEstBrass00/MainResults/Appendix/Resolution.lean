/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefinedDefs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rounding the approximation grid and the complement parameter in Appendix A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined

variable {N M k : ℕ}

/-- The smallest even grid above the real threshold adds at most one
place to the grid specified by the original ceiling. -/
theorem even_cost (m : ℕ) :
    nextApproxCountFinalGrid m ≤ nextApproxCountFinalGridEven m ∧
    nextApproxCountFinalGridEven m ≤ nextApproxCountFinalGrid m + 1 := by
  refine ⟨by exact_mod_cast nextApproxCountFinalGrid_le_even m, ?_⟩
  have h₁ := Nat.le_ceil (10 * pi * (m:ℝ))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 5 * pi * (m:ℝ) by positivity)
  have h : nextApproxCountFinalGridEven m < nextApproxCountFinalGrid m + 2 := by
    unfold nextApproxCountFinalGridEven nextApproxCountFinalGrid
    have hh : (2:ℝ) * ⌈5 * pi * (m:ℝ)⌉₊ < (⌈10 * pi * (m:ℝ)⌉₊:ℝ) + 2 := by
      linarith only [h₁, h₂]
    exact_mod_cast hh
  omega

theorem first_ceiling : ⌈9 * pi * (2:ℝ)^1⌉₊ = 57 := by
  have lo : 56 < ⌈9 * pi * (2:ℝ)^1⌉₊ := by
    rw [Nat.lt_ceil]
    norm_num
    linarith only [Real.pi_gt_d4]
  have hi : ⌈9 * pi * (2:ℝ)^1⌉₊ ≤ 57 := by
    rw [Nat.ceil_le]
    norm_num
    linarith only [Real.pi_lt_d4]
  omega

theorem no_complement (N : ℕ) (ε : ℝ) :
    nextApproxCountL2 ε N 0 0 = 1 := by
  simp [nextApproxCountL2]

theorem chosen_scale :
    nextApproxCountM1 (1/4) 57 1 = 228 ∧
    (1 / sqrt (1/4) * 57 * (1+1) : ℝ) = 228 := by
  have hr : sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  norm_num [nextApproxCountM1, hr]

theorem odd_grid : nextApproxCountFinalGrid 228 = 7163 := by
  unfold nextApproxCountFinalGrid
  have lo : 7162 < ⌈10 * pi * (228:ℕ)⌉₊ := by
    rw [Nat.lt_ceil]
    push_cast
    linarith only [Real.pi_gt_d6]
  have hi : ⌈10 * pi * (228:ℕ)⌉₊ ≤ 7163 := by
    rw [Nat.ceil_le]
    push_cast
    linarith only [Real.pi_lt_d6]
  omega

theorem even_grid : nextApproxCountFinalGridEven 228 = 7164 := by
  have h := even_cost 228
  rw [odd_grid] at h
  have hd := nextApproxCountFinalGridEven_even 228
  omega

/-- At full marking and tolerance one the integer parameter already
exceeds any fixed multiple of the claimed shrinking scale for large N. -/
theorem complement_obstruction {c : ℝ} (hc : 0 ≤ c) (hn : c^2 < (N:ℝ)) (a b : ℝ) :
    c * sqrt (((N:ℝ) - N + 1) / (1 * N)) <
      (nextApproxCountL2 1 N a b : ℝ) := by
  have hp : 0 < (N:ℝ) := (sq_nonneg c).trans_lt hn
  have hl := (Real.lt_sqrt hc).mpr hn
  rw [sub_self, zero_add, one_mul, Real.sqrt_div (by norm_num), Real.sqrt_one,
    ← mul_div_assoc, mul_one]
  exact lt_of_lt_of_le ((div_lt_one (Real.sqrt_pos.mpr hp)).mpr hl)
    (by exact_mod_cast nextApproxCountL2_ge_one 1 N a b)

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
