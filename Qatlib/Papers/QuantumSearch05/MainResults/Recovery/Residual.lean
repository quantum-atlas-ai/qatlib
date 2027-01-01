/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.CoherentFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A residual classical error after coherent correction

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
namespace Parity
variable {n : ℕ}

/-- A flipped data bit always gives a different classical message. -/
theorem flipped_ne (m : Reg n) (i : Fin n) : flip m i ≠ m := by
  intro h
  have he := congrFun h i
  simp [flip] at he

/-- In the rotated example the single-pass odd syndrome has probability sin²(θ/2). -/
theorem noisy_missed (m : Reg n) (i : Fin n) (θ : ℝ) :
    missed m (noisy i θ) = Real.sin (θ/2)^2 := by
  have h : MeasureProb (initial m (noisy i θ)) (clean n) = Real.cos (θ/2)^2 := by
    rw [MeasureProb,sum_eq_single_of_mem (m,false) (by simp [clean])]
    · simp [BornProb,noisy_initial,Ket,-Complex.ofReal_cos]
    intro p hp hne
    have hn : p ≠ (flip m i,true) := by
      rintro rfl
      simp [clean] at hp
    simp [BornProb,noisy_initial,Ket,hne,hn]
  rw [missed,h]
  linarith only [Real.sin_sq_add_cos_sq (θ/2)]

/-- The single-flip noise can be arbitrarily weak, and the output
message error goes as the sixth power of its amplitude. -/
theorem noisy_error (m : Reg n) (i : Fin n) (θ : ℝ) :
    MeasureProb (finalState m (noisy i θ)) (wrong m) = Real.sin (θ/2)^6 := by
  have hz : initial m (noisy i θ) (m,true) = 0 := by
    simp [noisy_initial,Ket,(flipped_ne m i).symm]
  rw [data_only (noisy_unitary _ _) (noisy_support _ _ _) hz,noisy_missed,← pow_mul]

/-- The exact example has initial error 1/4 and final error 1/64.
Thus reducing a coherent single-bit error does not guarantee its removal. -/
theorem quarter (m : Reg n) (i : Fin n) :
    missed m (noisy i (Real.pi/3)) = 1/4 ∧
    MeasureProb (finalState m (noisy i (Real.pi/3))) (wrong m) = 1/64 := by
  rw [noisy_missed,noisy_error,show Real.pi/3/2 = Real.pi/6 by ring,Real.sin_pi_div_six]
  norm_num

/-- Strictly positive residual under the reversible one-flip hypotheses
with a nonzero initial probability of success. -/
theorem no_perfect (m : Reg n) (i : Fin n) :
    ∃ C : Matrix (Packet n) (Packet n) ℂ, C ∈ unitaryGroup (Packet n) ℂ ∧
      OneFlip m C ∧ 0 < missed m C ∧ missed m C < 1 ∧
      0 < MeasureProb (finalState m C) (wrong m) := by
  refine ⟨noisy i (Real.pi/3),noisy_unitary _ _,noisy_support _ _ _,?_⟩
  rw [(quarter m i).1,(quarter m i).2]
  norm_num

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
