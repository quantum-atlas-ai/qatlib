/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Orbit
public import Qatlib.Papers.QCounting98.MainResults.Count.ZeroLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A spurious zero peak on every clock size for the literal iterate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.FirstRegister

open Matrix
open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QCounting98.MainResults.Count
open Real (pi sqrt)
open scoped Classical

variable {P : ℕ} [NeZero P]

/-- The observed law after Steps 1, 2 and 4. Step 1 uses the intended
initial preparation, so the only issue here is the first-register test. -/
def distribution (P : ℕ) [NeZero P] : FinDist (Fin P) where
  prob z := ∑ i, ‖positiveState P Q start (z, i)‖ ^ 2
  nonneg z := sum_nonneg (fun _ _ => sq_nonneg _)
  sum_one := by
    have hn := positive_normalized (NeZero.pos P) legal
      (show Normalized start from normalized_applyGate unitary (normalized_ket _))
    rw [Normalized, Fintype.sum_prod_type] at hn
    exact hn

/-- All values of the all-zero data amplitude are real and at least one half. -/
theorem positive_coordinate (m : ℕ) :
    1/2 ≤ (ApplyGate (Q ^ m) start (false, false)).re := by
  rcases orbit m with he | he | he
  · rw [he, start, prepared]
    norm_num [vec]
  · rw [he]
    norm_num [Qatlib.Foundations.PureStateMath.Ket]
  · rw [he]
    norm_num [third, vec]

/-- There is constructive interference at the zero label even as the
precision grows. Only one data coordinate is needed for the bound. -/
theorem zero_peak : 1/4 ≤ (distribution P).prob 0 := by
  have hs : (P : ℝ) * (1/2) ≤
      (∑ m : Fin P, ApplyGate (Q ^ m.val) start (false, false)).re := by
    rw [Complex.re_sum]
    simpa using (sum_le_sum (s := univ) (fun m _ => positive_coordinate (m : Fin P).val))
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hc : 1/2 ≤ (positiveState P Q start (0, (false, false))).re := by
    rw [zero_label, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact (le_inv_mul_iff₀ hp).mpr hs
  have he := hc.trans (Complex.re_le_norm _)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) he 2
  norm_num at hh
  exact hh.trans (single_le_sum (f := fun i => ‖positiveState P Q start (0, i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ (false, false)))

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
