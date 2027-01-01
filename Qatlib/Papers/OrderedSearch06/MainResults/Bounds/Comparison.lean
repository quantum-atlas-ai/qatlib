/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Harmonic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transferring the cited general lower bound to the source SDP and circuit models
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

open General

/-- Harmonic numbers dominate the logarithm used in the cited bound. -/
theorem log_bound (n : ℕ) [NeZero n] :
    quantumLowerBound n ≤ ((harmonic n : ℝ)-1)/π := by
  have ht : (n:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.le_succ n
  have hl := (Real.log_le_log (by exact_mod_cast NeZero.pos n) ht).trans (log_add_one_le_harmonic n)
  exact div_le_div_of_nonneg_right (sub_le_sub hl le_rfl) Real.pi_pos.le

/-- A rigorous interval for the coefficient quoted as about 0.221. -/
theorem binary_coefficient :
    (22063:ℝ)/100000 < Real.log 2 / π ∧ Real.log 2 / π < 22064/100000 := by
  rw [lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor
  · linarith only [Real.pi_lt_d6,Real.log_two_gt_d9]
  · linarith only [Real.pi_gt_d6,Real.log_two_lt_d9]

/-- The lower bound with the additive term retained when changing base. -/
theorem binary_value (x : ℝ) :
    quantumLowerBound x = (Real.log 2 / π) * Real.logb 2 x - 1/π := by
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold quantumLowerBound Real.logb
  field_simp

variable [NeZero n]

/-- The cited exact comparison bound applies directly to any feasible
point of the small SDP via its measured circuit implementation. -/
theorem sdp_lower (h : PaperSDP n k) :
    quantumLowerBound n ≤ ((harmonic n : ℝ)-1)/π ∧ ((harmonic n : ℝ)-1)/π ≤ k := by
  obtain ⟨_,ho,C,ψ,hu,hp,hq,hsol⟩ := canonical h
  have he := exact_readout ho (gap_separated n) hu hp hsol
  have hl := harmonic_bound _ polarity_norm hu hp he
  exact ⟨log_bound n,hl.trans (by exact_mod_cast hq)⟩

/-- The literal query word in equation (7) obeys the logarithmic bound. -/
theorem equation_lower (h : EquationSeven n k) : quantumLowerBound n ≤ k :=
  (sdp_lower (of_seven h)).1.trans (sdp_lower (of_seven h)).2

variable [Fintype ι] [DecidableEq ι]

/-- The same result on every finite workspace with arbitrary unit phases. -/
theorem phase_lower (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {E : Fin n → Finset ι} (hd : Separated E)
    (h : FixedSpaceQueryUpperBound (oracle a s) E 0 k) : quantumLowerBound n ≤ k := by
  obtain ⟨hl,hu⟩ := sdp_lower (necessary a hs hd h)
  exact hl.trans hu

/-- The XOR comparison convention has the same lower bound, including
when the response qubit is entangled with the workspace. -/
theorem xor_lower (a : ι → Fin n) {E : Fin n → Finset (ι × Bool)} (hd : Separated E)
    (h : FixedSpaceQueryUpperBound (fun j : Fin n =>
      Qatlib.Concepts.QueryWordCore.QueryMachinery.BitOracleOn
        (fun i => decide (a i < j))) E 0 k) : quantumLowerBound n ≤ k := by
  obtain ⟨hl,hu⟩ := sdp_lower (bit_necessary a hd h)
  exact hl.trans hu

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
