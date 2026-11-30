/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.MajorityAndRestriction

@[expose] public section

open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.MajorityAndRestriction
open Qatlib.Concepts.QueryComplexity.DegreeMethod.MajorityAndRestriction.ProgramRestriction
open Qatlib.Concepts.QueryComplexity.DegreeMethod.MajorityAndRestriction.Restrict

/-! Concrete regression for majority under restriction: the old pad-with-one counterexample, the AND semantics of pad-with-zero, the superposed-address bypass, and the sharp constants. -/
set_option autoImplicit false
noncomputable section
namespace Tests.MajorityAndRestrictionRegression
open Matrix
open scoped Classical

/-- For `K = 2`, the old pad-with-one reading returns true while the AND semantics returns false. -/
example : MajorityBit (![true,true,false] : Fin 3 → Bool) = true ∧
    (decide (∀ i : Fin 2, (![true,false] : Fin 2 → Bool) i = true)) = false := by
  decide

/-- For `K = 1` there are no padding addresses, and the result is still one unknown Boolean bit. -/
example (x : Fin 1 → Bool) : MajorityBit (padding 0 x) = x 0 := by
  rw [majority_padding]
  simp [Fin.forall_fin_one]

example (x : Fin 2 → Bool) : MajorityBit (padding 1 x) = (x 0 && x 1) := by
  rw [majority_padding]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [Fin.forall_fin_two,h0,h1]

/-- The two address components straddle the active/inactive branches; this vector is used to check amplitudes and is not claimed to be normalised. -/
def crossing : QState (Restrict.Data (Fin 3) Unit) :=
  fun p => if p.1.1 = 0 ∨ p.1.1 = 2 then if p.1.2 then 0 else 1 else 0

/-- The inactive address still performs a real query, but the output target stays false. -/
example (x : Fin 2 → Bool) :
    Run (TensorGate (BitOracleOn x) 1)
      (Restrict.compile (0 : Fin 2) (majoritySlot 1) (majorityActive 1) [.query])
      (Restrict.embedded 0 crossing) ((0,false),((2,false),())) = Plus false := by
  rw [Restrict.run_compile]
  simp [Restrict.embedded,TensorState,Run,applyGate_bitOracleOn_workspace,
    flipWorkspace,Restrict.restrictedInput,majorityActive,crossing,Qatlib.Foundations.PureStateMath.Ket]

/-- The target of the active address indeed receives the input bit and is not bypassed. -/
example (x : Fin 2 → Bool) :
    Run (TensorGate (BitOracleOn x) 1)
      (Restrict.compile (0 : Fin 2) (majoritySlot 1) (majorityActive 1) [.query])
      (Restrict.embedded 0 crossing) ((0,false),((0,x 0),())) = Plus false := by
  rw [Restrict.run_compile]
  cases h : x 0 <;>
    simp [Restrict.embedded,TensorState,Run,applyGate_bitOracleOn_workspace,
      flipWorkspace,Restrict.restrictedInput,majorityActive,majoritySlot,crossing,
      Qatlib.Foundations.PureStateMath.Ket,h]

/-- The concrete two-query word is not collapsed into a single query, and four routing gates are added. -/
example : QueryCount (Restrict.compile (0 : Fin 2) (majoritySlot 1) (majorityActive 1)
    ([.query,.query] : Circuit (Restrict.Data (Fin 3) Unit))) = 2 ∧
    GateCount (Restrict.compile (0 : Fin 2) (majoritySlot 1) (majorityActive 1)
    ([.query,.query] : Circuit (Restrict.Data (Fin 3) Unit))) = 4 := by
  rw [Restrict.compile_queries,Restrict.compile_gates]
  decide

/-- With three input bits in total the lower bound is `2`, not the weak one-query bound. -/
example : 2 ≤ zeroErrorMinimum false (@MajorityBit 3) := by
  simpa using (majority_minima_lower 1).1

example : 1 ≤ exactMinimum (@MajorityBit 1) := by
  simpa using (majority_minima_lower 0).2.2

#print axioms Restrict.query_simulation
#print axioms ProgramRestriction.zeroError_compile
#print axioms Qatlib.Concepts.QueryComplexity.DegreeMethod.sameCircuit_and_lower
#print axioms majority_zeroError_lower
#print axioms Qatlib.Concepts.QueryComplexity.DegreeMethod.MajorityAndRestriction.odd_majority_query_program_and_minimum_lower_bounds
end Tests.MajorityAndRestrictionRegression
