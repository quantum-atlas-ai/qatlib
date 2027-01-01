/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.FirstRegister.Zero
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Windows
public import Qatlib.Papers.QCounting98.MainResults.Count.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A first-register reflection violates Theorem 6 even with the intended preparation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.FirstRegister

open Matrix
open Finset hiding pi
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Real (pi sqrt)
open scoped Classical

variable {P : ℕ} [NeZero P]

/-- The printed strict event for the same predicate and same preparation. -/
def within (P : ℕ) (z : Fin P) : Prop :=
  let a := MeasureProb start marked
  |foldedEstimate P z - a| < 2 * pi / P * sqrt a + pi ^ 2 / P ^ 2

/-- The error bound is already below 1/4 at precision sixteen. -/
theorem misses_zero (hp : 16 ≤ P) : ¬ within P 0 := by
  have hn : (16:ℝ) ≤ P := by exact_mod_cast hp
  have hh : sqrt (1/4) = 1/2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₁ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*pi) (by norm_num) hn
  have h₂ := div_le_div_of_nonneg_left (sq_nonneg pi) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hn 2)
  have he : foldedEstimate P 0 = 0 := by simp [foldedEstimate, sourceFold]
  simp only [within, start, initial, he, zero_sub, abs_neg, abs_of_nonneg (by norm_num :
    (0:ℝ) ≤ 1/4), hh, not_lt]
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- For every sufficiently fine grid the measured success probability is
strictly below the claimed confidence. This includes power-of-two grids. -/
theorem confidence_fails (hp : 16 ≤ P) :
    chance (distribution P) (within P) ≤ 3/4 ∧ 3/4 < 8/pi^2 := by
  have hs := add_sum_erase (univ : Finset (Fin P)) (distribution P).prob (mem_univ 0)
  rw [(distribution P).sum_one] at hs
  refine ⟨le_trans ?_ (show ∑ x ∈ univ.erase 0, (distribution P).prob x ≤ 3/4 by
    linarith [zero_peak (P := P)]),
    lt_of_lt_of_le (by norm_num) Qatlib.Papers.QCounting98.MainResults.Frequency.four_fifths⟩
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    subst z
    exact misses_zero hp (mem_filter.mp hz).2
  exact fun z _ _ => (distribution P).nonneg z

omit [NeZero P] in
/-- On the identical state and predicate, the complete zero-label reflection
restores the confidence bound, including at precision sixteen. -/
theorem corrected (V : Preparation P) (hp : 16 ≤ P) :
    8/pi^2 ≤ chance (clock V.unitary unitary V.index (false,false)
      (fun p => p.1)) (within P) :=
  (theorem6 V unitary (false,false) (fun p => p.1) (by omega)).2

end Qatlib.Papers.QCounting98.MainResults.FirstRegister
