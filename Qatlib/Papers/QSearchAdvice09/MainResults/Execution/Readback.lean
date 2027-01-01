/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Controller
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full output law of Algorithm 2 including the failure symbol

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

namespace Unknown
variable {p : Fin n → ℝ}

open Qatlib.Concepts.AmplitudeCore.CountedPower
variable (e : Layout n d)

/-- Decode the measured address i and its checked response j. -/
def decodeTest (i j : Fin d) : Option (Fin n) :=
  if (e i).1.2=1 ∧ (e j).1.2=0 then some (e i).1.1 else none

theorem tested_bit (x : Fin n) (i : Fin d) :
    Run (query e x) (check e) (Ket i) = Ket (toggle e x i) ∧
    decodeTest e i (toggle e x i) = if i = slot e x then some x else none := by
  refine ⟨checked e x i,?_⟩
  have ht : ((e i).1.2=1 ∧ (e (toggle e x i)).1.2=0) ↔ i=slot e x := by
    rw [slot_eq,toggle,e.apply_symm_apply]
    by_cases ha : x=(e i).1.1 <;> by_cases hb : (e i).1.2=1 <;> simp [ha,hb]
  simp only [decodeTest,ht]
  by_cases h : i=slot e x
  · simp [h,slot]
  · simp [h]

/-- Actual state just before the candidate measurement. -/
def state (a : Fin n) (U : Operator n) (k : ℕ) (x : Fin n) :=
  Run (query e x) (preparedAACircuit (extend e U) (slot e a) k) (Ket (slot e a))

/-- Classical readout law after measurement and deterministic verification. -/
def result (a : Fin n) (U : Operator n) (k : ℕ) (x : Fin n) (out : Option (Fin n)) :=
  ∑ i, if decodeTest e i (toggle e x i) = out then BornProb (state e a U k x) i else 0

theorem law (a : Fin n) (U : Operator n) (k : ℕ) (x : Fin n) (out : Option (Fin n))
    (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    let c := chance e (extend e U) (slot e a) k x
    result e a U k x out =
      (if some x = out then c else 0) + if none = out then 1-c else 0 := by
  have h := (prepared_aa_actual_circuit _ (slot e a) {slot e x} k (unitary e hu)).1
  have hn : Normalized (state e a U k x) :=
    normalized_run _ (query_unitary e x) _ h (normalized_ket _)
  let f := BornProb (state e a U k x)
  let i := slot e x
  have he : f i = chance e (extend e U) (slot e a) k x := by
    have t : MeasureProb (state e a U k x) {slot e x} =
        chance e (extend e U) (slot e a) k x := by
      rw [state,marked]
      exact born_probability (unitary e hu) (slot e a) {slot e x} k
    rw [MeasureProb,sum_singleton] at t
    exact t
  have hsum : ∑ j ∈ univ.erase i, f j = 1 - f i := by
    rw [sum_erase_eq_sub (mem_univ _)]
    exact congrArg (· - f i) (measureProb_univ hn)
  unfold result
  rw [← add_sum_erase _ _ (mem_univ i)]
  have hr : ∑ j ∈ univ.erase i,
      (if decodeTest e j (toggle e x j) = out then f j else 0) =
      if none = out then 1 - f i else 0 := by
    rw [← hsum]
    split
    · next h =>
      refine sum_congr rfl fun j hj => ?_
      rw [(tested_bit e x j).2,ite_eq_right (mem_erase.mp hj).1,ite_eq_left h]
    · next h =>
      refine sum_eq_zero fun j hj => ?_
      rw [(tested_bit e x j).2,ite_eq_right (mem_erase.mp hj).1,ite_eq_right h]
  dsimp only
  rw [hr,(tested_bit e x i).2,ite_eq_left (show i = slot e x from rfl),← he]

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
