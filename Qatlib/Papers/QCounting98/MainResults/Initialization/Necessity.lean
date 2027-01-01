/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Initialization.Peaks
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Windows

@[expose] public section

/-!
# Theorem 6 requires the initial data preparation to change with the iterate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Initialization

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath.Reflection
open Finset
open scoped Classical
open Qatlib.Papers.QCounting98.MainResults.Count

/-- The measured distribution for the two-replacement reading of Theorem 6. -/
def literalLaw : FinDist (Fin 4) where
  prob z := MeasureProb (Run (workspaceBitOracle noMarks) unchanged (Ket ((false, false), 0)))
    (univ.filter (fun x => x.2 = z))
  nonneg _ := measureProb_nonneg _ _
  sum_one := by
    have hn := legal.1.normalized_run (workspaceBitOracle_unitary noMarks)
      (normalized_ket ((false, false), (0 : Fin 4)))
    unfold Normalized at hn
    simp only [MeasureProb, sum_filter, BornProb]
    rw [sum_comm]
    simpa using hn

/-- The event specified by the theorem, with the target defined by the identity input. -/
def accurate (z : Fin 4) : Prop :=
  let a := MeasureProb (preparedAAState 1 false) (sourceMarked noMarks)
  |foldedEstimate 4 z - a| < 2 * Real.pi / 4 * Real.sqrt a + Real.pi ^ 2 / 4 ^ 2

/-- The half-turn peak fails the claimed accuracy test. -/
theorem fails_half : ¬ accurate 2 := by
  have he : foldedEstimate 4 2 = 1 := by
    unfold foldedEstimate
    rw [show sourceFold 4 2 = 2 by decide]
    norm_num
    rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  simp only [accurate, target, he, sub_zero, abs_one, Real.sqrt_zero, mul_zero, zero_add, not_lt]
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- Holding the initial Walsh preparation fixed makes the printed bound fail at
`P = 4`, even though there is no ancilla ambiguity. -/
theorem literal_failure :
    Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.chance literalLaw accurate ≤ 1/2 ∧
      1/2 < 8 / Real.pi ^ 2 := by
  have hl : literalLaw.prob 2 = 1 / 2 := half_at_two
  have hh := add_sum_erase (univ : Finset (Fin 4)) literalLaw.prob (mem_univ 2)
  rw [literalLaw.sum_one, hl] at hh
  refine ⟨le_trans ?_ (show ∑ x ∈ univ.erase 2, literalLaw.prob x ≤ 1/2 by linarith),
    lt_of_lt_of_le (by norm_num) Qatlib.Papers.QCounting98.MainResults.Frequency.four_fifths⟩
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    subst z
    exact fails_half (mem_filter.mp hz).2
  exact fun z _ _ => literalLaw.nonneg z

/-- Preparing the identity input in Step 1 restores the theorem on the same oracle
and clock. The general statement is `Count.theorem6`. -/
theorem initialized_success :
    8 / Real.pi ^ 2 ≤ Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.chance
      (clock (P := 4) (walsh 2).unitary
        (by simp : (1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup Bool ℂ) 0 false noMarks)
      accurate := by
  have h := (theorem6 (P := 4) (walsh 2)
    (by simp : (1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup Bool ℂ)
    false noMarks (by decide)).2
  simp only [Nat.cast_ofNat] at h
  exact h

end Qatlib.Papers.QCounting98.MainResults.Initialization
