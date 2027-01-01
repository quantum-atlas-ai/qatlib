/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Crossing
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# An interior test of the three printed ranges

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker

namespace Partial

/-- With one target call, the clock circuit gives the cube of the
unmarked fraction at every register size. -/
theorem clock_one {n : ℕ} (S : Finset (Reg n)) :
    1-clockSuccess S 1 = (1-fraction S)^3 := by
  have h := clock_probability n S 1
  dsimp only at h
  rw [(clock_counts (ZeroStr n) 1).1] at h
  rw [clockSuccess,h,sub_sub_cancel]
  rfl

/-- All three ranges printed in Section 5 fail at the very same interior
point. The witnesses run on eight data qubits with a budget of one query. -/
theorem interior :
    ∃ S : Finset (Reg 8), S.card = 193 ∧ 3/4 < fraction S ∧ fraction S < 1 ∧
      preparedDataQueries (program (Reg 8) 1) = 1 ∧
      preparedDataQueries ((fixedPointTargetWord (ZeroStr 8) 1).map extendStep) = 1 ∧
      6/100 < ClassicalPick.sampleRisk Sᶜ 1 ∧ success S 1 < 94/100 ∧
      16/10000 < 1-clockSuccess S 1 := by
  have hsize : 193 ≤ (Finset.univ : Finset (Reg 8)).card := by
    rw [card_univ,card_reg]
    norm_num
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨S,hS,?_,?_,(program_counts 1).1,(clock_counts (ZeroStr 8) 1).1,?_,?_,?_⟩
  · norm_num [fraction,hS,card_reg]
  · norm_num [fraction,hS,card_reg]
  · rw [ClassicalPick.sampleRisk_eq,card_compl,hS,card_reg]
    norm_num
  · rw [once]
    norm_num [younesSuccess,fraction,hS,card_reg]
  · rw [clock_one]
    norm_num [fraction,hS,card_reg]

/-- Even allowing half a unit in the last displayed decimal, none of
the three reported percentages is the uniform mean. -/
theorem percentages :
    4*(∫ f in (3/4:ℝ)..1, classicalTwoPickFailure f) < 3115/100000 ∧
    3125/100000 < 4*(∫ f in (3/4:ℝ)..1, younesFailure f) ∧
    4*(∫ f in (3/4:ℝ)..1, phaseShiftFailure f) < 75/10000 := by
  rw [classical_two_pick_uniform_mean,younes_uniform_mean,phase_shift_uniform_mean]
  norm_num

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
