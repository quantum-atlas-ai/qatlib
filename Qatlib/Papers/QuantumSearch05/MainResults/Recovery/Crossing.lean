/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Thirteen
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ClockWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# An exact crossing between sampled points of the thirteen-query curves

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
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unmarked fraction is dyadic, so it occurs in a finite qubit register. -/
def witness : ℝ := 1072582778121175795/18446744073709551616

/-- At this fraction, partial diffusion has strictly smaller failure probability.
The inequality only compares this point and is independent of the uniform prior. -/
theorem reversed :
    0 < witness ∧ witness < 1/4 ∧ loss 13 witness < witness^27 := by
  rw [loss13]
  norm_num [amplitude13,witness]

/-- Ordinary success after running the clock-based oracle word. -/
def clockSuccess {n : ℕ} (S : Finset (Reg n)) (m : ℕ) :=
  let w := (fixedPointTargetWord (ZeroStr n) m).map extendStep
  let v := evaluatePrepared (sixOracle S) (beside (HadamardN n)) w *ᵥ loaded (Ket (ZeroStr n))
  ∑ x ∈ S, ∑ b, BornProb v (x,b)

/-- The exponent 27 here belongs to thirteen queries, since this is depth three. -/
theorem clock_thirteen {n : ℕ} (S : Finset (Reg n)) :
    1-clockSuccess S 3 = (1-fraction S)^27 := by
  have h := clock_probability n S 3
  dsimp only at h
  rw [(clock_counts (ZeroStr n) 3).1,phase_calls] at h
  rw [clockSuccess,h,sub_sub_cancel]
  rfl

/-- Reversal on two genuine finite words with the same thirteen-query charge. -/
theorem finite_crossing :
    ∃ S : Finset (Reg 64), 3/4 < fraction S ∧ fraction S < 1 ∧
      preparedDataQueries (program (Reg 64) 13) = 13 ∧
      preparedDataQueries ((fixedPointTargetWord (ZeroStr 64) 3).map extendStep) = 13 ∧
      clockSuccess S 3 < success S 13 := by
  have hsize : 17374161295588375821 ≤ (Finset.univ : Finset (Reg 64)).card := by
    rw [card_univ,card_reg]
    norm_num
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq hsize
  have he : 1-fraction S = witness := by
    rw [fraction,hS,card_reg]
    norm_num [witness]
  refine ⟨S,by linarith only [he,reversed.2.1],by linarith only [he,reversed.1],
    (program_counts 13).1,(clock_counts (ZeroStr 64) 3).1.trans phase_calls,?_⟩
  have h₁ := failure S 13
  have h₂ := clock_thirteen S
  rw [he] at h₁ h₂
  linarith only [h₁,h₂,reversed.2.2]

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
