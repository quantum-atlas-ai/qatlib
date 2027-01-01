/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Reward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subnormalized pure branches and continuation costs

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

/-- Multiplying an amplitude factor scales its branch mass quadratically. -/
theorem scale_mass (a : ℂ) (A : Operator d) :
    mass (a • A) = ‖a‖^2 * mass A := by
  rw [entries,entries]
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]

/-- The same scaling holds for all statistics of every continuation. -/
theorem scale_reward {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P)
    (r : Reader n) (A : Operator d) (x : Fin n) (u v : ℝ) (a : ℂ) :
    reward O P r (a • A) x u v = ‖a‖^2 * reward O P r A x u v := by
  induction P generalizing A r with
  | halt b =>
    rw [final_value,final_value,scale_mass]
    split <;> ring
  | step c P ih =>
    cases c with
    | gate G =>
      rw [free,free,Matrix.mul_smul,ih hp.2]
    | query =>
      rw [paid (P := P) ho hp,paid (P := P) ho hp,Matrix.mul_smul,ih hp,scale_mass]
      ring
  | instrument s K next ih =>
    rw [observed,observed,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul,ih i (hp.2 i)]

/-- A pure state encoded with one nonzero reference column. -/
def column (z : Fin d) (φ : QState (Fin d)) : Operator d :=
  Matrix.of fun i j => if j=z then φ i else 0

/-- Matrix multiplication evolves the encoded state in the same column. -/
theorem column_step (G : Operator d) (z : Fin d) (φ : QState (Fin d)) :
    G * column z φ = column z (G *ᵥ φ) := by
  ext i j
  by_cases h : j=z <;> simp [column,Matrix.mul_apply,h,mulVec,dotProduct]

/-- The column mass is exactly the Born mass of the whole register. -/
theorem column_mass (z : Fin d) (φ : QState (Fin d)) :
    mass (column z φ) = MeasureProb φ univ := by
  rw [entries]
  unfold MeasureProb
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single z]
  · simp [column,BornProb]
  · intro j _ hj; simp [column,hj]
  · simp

/-- Evaluation on a pure input. The reference label z is fixed and
never participates in an operation. -/
def play (O : Operator d) (P : Plan n d) (z : Fin d) (φ : QState (Fin d))
    (x : Fin n) (u v : ℝ) := reward O P.tree P.decoder (column z φ) x u v

/-- State scaling commutes with calling an arbitrary search procedure. -/
theorem scaled {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    (P : Plan n d) (z : Fin d) (φ : QState (Fin d)) (x : Fin n) (u v : ℝ) (a : ℂ) :
    play O P z (a • φ) x u v = ‖a‖^2 * play O P z φ x u v := by
  have he : column z (a • φ) = a • column z φ := by
    ext i j
    by_cases h : j=z <;> simp [column,h]
  rw [play,play,he,scale_reward ho P.legal]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
