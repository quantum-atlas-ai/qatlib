/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.QuerySpaceExtensions
public import QatlibTests.ResourceBoundsTransportRegression
public import QatlibTests.QuerySpaceAccountingRegression

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Foundations.PureStateMath.BornBridge

/-!
# Query-space extensions next layer: strict regression consumer

This module is the strict regression consumer of the *next* construction layer
of the query-space extensions.  It anchors the layer, so the whole-project
build and the whole-project axiom audit actually compile and audit the layer.

The import of `QatlibTests.ResourceBoundsTransportRegression` is retained:
the resource-bounds transport layer is a separate construction, loaded
here through its own strict regression consumer so that the global closure check
of this anchor actually exercises it.

The checked consumers are:

* the clean-ancilla transport with its explicit *scope ledger* (clean
  product initialization, lifted fixed gates, product oracle, product output
  POVM) and the preserved syntactic counts, on a concrete circuit; the
  corrected negative-weight adversary transport through the *actual* adaptive
  purification bridge; and the explicit evidence that the **unrestricted**
  reading of that transport is false, on the fixed five-bit instance.
* the general no-baseline phase→bit impossibility for a real-angle
  phase family, on a concrete phase family, a concrete offset, a concrete
  circuit and a concrete readout event; and the value readout law over a
  general finite abelian group, on a concrete value function, including the
  zero-mass output branch.
* the corrected hybrid distance bound for unitary oracles, on a
  concrete oracle pair and a concrete one-query circuit; and the truncated tail
  law of a finite adaptive tree.
-/
set_option autoImplicit false

namespace Tests.QuerySpaceExtensionsCompletionRegression

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate

/-- The anchor reaches the next-layer interface. -/
example : True := trivial

#check Qatlib.Concepts.QueryComplexity.DegreeMethod.clause1_endpoint
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.clause2_endpoint
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.clause3_endpoint
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.cleanSpaceScope_transport
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.cleanSpaceScope_exists
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.correctedBridgeAdversaryTransport_fixed
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.unrestrictedAdversaryTransport_false
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.unrestrictedAdversaryTransport_not_universal
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.normalizedTreeAdversaryBound_fixed
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.generalNoBaselinePhaseToBit_fixed
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.generalValueReadoutLaw_fixed
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.unitaryHybridDistance_fixed
#check Qatlib.Concepts.QueryComplexity.DegreeMethod.truncatedTailLaw_fixed

/-! ## The clean-ancilla scope ledger and the corrected adversary transport -/

/-- **The scope ledger of the clean-ancilla transport is realized.**  The lifted
circuit and the clean product start state satisfy all four model-class clauses
of the scope ledger, and the three syntactic counts are preserved. -/
example (O : Bool → Matrix (Fin 2) (Fin 2) ℂ) (Acc : Bool → Finset (Fin 2))
    (C : Circuit (Fin 2)) (ψ₀ : QState (Fin 2)) :
    cleanSpaceScope O Acc 0 C ψ₀ (LiftCircuitTo (Fin 2) C) (TensorState ψ₀ (Ket 0)) ∧
      QueryCount (LiftCircuitTo (Fin 2) C) = QueryCount C ∧
      GateCount (LiftCircuitTo (Fin 2) C) = GateCount C ∧
      Size (LiftCircuitTo (Fin 2) C) = Size C := by
  have hscope := cleanSpaceScope_exists O Acc (0 : Fin 2) C ψ₀
  exact ⟨hscope, queryCount_liftCircuitTo (Fin 2) C, gateCount_liftCircuitTo (Fin 2) C, size_liftCircuitTo (Fin 2) C⟩

/-- **A concrete clean-ancilla transport.**  The source circuit is lifted to
`Fin 2 × Fin 2`; the transported run has the *same* measured query count, the
same gate count, the same size, and reports the *same* acceptance probability
on every instance of the family. -/
example (O : Bool → Matrix (Fin 2) (Fin 2) ℂ) (Acc : Bool → Finset (Fin 2))
    (C : Circuit (Fin 2)) (ψ₀ : QState (Fin 2)) (hC : IsUnitaryCircuit C) :
    QueryCount (LiftCircuitTo (Fin 2) C) = QueryCount C ∧
      GateCount (LiftCircuitTo (Fin 2) C) = GateCount C ∧
      Size (LiftCircuitTo (Fin 2) C) = Size C ∧
      (∀ f : Bool,
        MeasureProb (Run (ancillaOracle (J := Fin 2) O f) (LiftCircuitTo (Fin 2) C)
            (TensorState ψ₀ (Ket 0))) (ancillaReadout (Acc f))
          = MeasureProb (Run (O f) C ψ₀) (Acc f)) := by
  have hscope := cleanSpaceScope_exists O Acc (0 : Fin 2) C ψ₀
  have htr := cleanSpaceScope_transport O Acc (0 : Fin 2) C ψ₀ (LiftCircuitTo (Fin 2) C)
    (TensorState ψ₀ (Ket 0)) hC hscope
  exact ⟨queryCount_liftCircuitTo (Fin 2) C, gateCount_liftCircuitTo (Fin 2) C, size_liftCircuitTo (Fin 2) C,
    fun f => htr.2.2.2.2.2.2.2 f⟩

/-- **The degenerate empty circuit is transported with zero cost.**  The empty
source circuit lifts to the empty transported circuit, and the scope ledger of
the clean-ancilla transport is still realized on it. -/
example (ψ₀ : QState (Fin 2)) :
    QueryCount (LiftCircuitTo (Fin 2) ([] : Circuit (Fin 2))) = 0 ∧
      Size (LiftCircuitTo (Fin 2) ([] : Circuit (Fin 2))) = 0 ∧
      cleanSpaceScope (fun _ : Bool => (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun _ : Bool => ({0} : Finset (Fin 2))) (0 : Fin 2) ([] : Circuit (Fin 2)) ψ₀
        (LiftCircuitTo (Fin 2) ([] : Circuit (Fin 2))) (TensorState ψ₀ (Ket 0)) := by
  exact ⟨queryCount_liftCircuitTo (Fin 2) [], size_liftCircuitTo (Fin 2) [],
    cleanSpaceScope_exists _ _ (0 : Fin 2) [] ψ₀⟩

/-- **The unrestricted reading of the adversary transport is false on the
concrete five-bit instance.**  The one-query tree is well formed and has
depth `1`, and the unrestricted inequality fails there; hence the fixed-space
conclusion may not be renamed into an unrestricted one. -/
example :
    observedWellFormed geP ∧
      observedQueryDepth geP = 1 ∧
      ¬ (unrestrictedAdversaryTransport geInput geF geΓ 0 geP) :=
  ⟨observedWellFormed_geP, observedQueryDepth_geP, unrestrictedAdversaryTransport_false⟩

/-- **The unrestricted reading is not rescued by re-naming.**  No family of
instances satisfies the unrestricted transport. -/
example : ¬ (∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (input : X → Fin n → Bool) (f : X → Bool) (Γ : Matrix X X ℂ) (ε : ℝ)
    (P : ObservedCircuit ((Fin n × Bool) × W)),
    unrestrictedAdversaryTransport input f Γ ε P) :=
  unrestrictedAdversaryTransport_not_universal

/-! ## The general phase direction and the general value direction -/

/-- **The general no-baseline phase→bit impossibility.**  For a *general*
real-angle phase family and *any* constant offset, the two phase oracles are
observationally identical for every circuit and every readout event. -/
example (θ : Fin 3 → ℝ) (c : ℝ) (C : Circuit (Fin 3)) (ψ : QState (Fin 3))
    (S : Finset (Fin 3)) :
    MeasureProb (Run (phaseOracleOffset θ c) C ψ) S
      = MeasureProb (Run (phaseOracleOfAngle θ) C ψ) S :=
  generalNoBaselinePhaseToBit_fixed θ c C ψ S

/-- **The same impossibility on a concrete two-point phase family, a concrete
offset, a concrete one-query circuit and a concrete readout event.** -/
example (θ : Fin 2 → ℝ) (c : ℝ) :
    MeasureProb (Run (phaseOracleOffset θ c) ([Step.query] : Circuit (Fin 2)) (Ket 0)) {0}
      = MeasureProb (Run (phaseOracleOfAngle θ) ([Step.query] : Circuit (Fin 2)) (Ket 0)) {0} :=
  generalNoBaselinePhaseToBit_fixed θ c ([Step.query] : Circuit (Fin 2)) (Ket 0) {0}

/-- **The value readout law over a general finite abelian group.**  One value
access on the product state reports exactly the fiber mass of the value
function at the observed output value. -/
example (v : Fin 3 → ZMod 4) (ψ : QState (Fin 3)) (z : ZMod 4) :
    MarginalProbRight (Run (AddOracle v) ([Step.query] : Circuit (Fin 3 × ZMod 4))
        (TensorState ψ (Ket 0))) {z} = valueFiberMass v ψ z :=
  generalValueReadoutLaw_fixed v ψ z

/-- **The concrete fiber mass, including the zero-mass output branch.**  A value
function on a one-point alphabet has fiber mass `1` at its own value and `0` at
every other output value. -/
example (v : Fin 1 → ZMod 4) (z : ZMod 4) :
    valueFiberMass v (Ket 0) z = if v 0 = z then 1 else 0 := by
  simp [valueFiberMass, Qatlib.Foundations.PureStateMath.Ket]

/-! ## The corrected hybrid bound and the finite stopping law -/

/-- **The corrected hybrid distance bound for unitary oracles.**  Two unitary
oracles and a concrete one-query circuit: the two runs end within the
telescoped bound `Q · ‖O - O'‖`. -/
example (O O' : Matrix (Fin 2) (Fin 2) ℂ) (hO : O ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hO' : O' ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ : QState (Fin 2))
    (hψ : Normalized ψ) (Q : ℕ) (hQ : QueryCount ([Step.query] : Circuit (Fin 2)) ≤ Q) :
    ‖toEuclidean_fromVec (Run O ([Step.query] : Circuit (Fin 2)) ψ)
        - toEuclidean_fromVec (Run O' ([Step.query] : Circuit (Fin 2)) ψ)‖
      ≤ (Q : ℝ) * oracleDistance O O' := by
  exact unitaryHybridDistance_fixed O O' ([Step.query] : Circuit (Fin 2)) ψ Q hO hO'
    (by simp) hψ hQ

/-- **The degenerate pair of identical oracles gives zero discrepancy.**  The
bound is attained at the trivial pair. -/
example (ψ : QState (Fin 2)) :
    ‖toEuclidean_fromVec (Run 1 ([Step.query] : Circuit (Fin 2)) ψ)
        - toEuclidean_fromVec (Run 1 ([Step.query] : Circuit (Fin 2)) ψ)‖ = 0 := by
  rw [sub_self, norm_zero]

/-- **The truncated tail law of a finite adaptive tree.**  At every truncation
level the acceptance splits into the within-`K` and beyond-`K` joint events and
the tail is Markov-bounded by the expected charge. -/
example (O : Matrix (Fin 2) (Fin 2) ℂ) (P : ObservedCircuit (Fin 2))
    (ψ : QState (Fin 2)) : truncatedTailLaw O P ψ :=
  truncatedTailLaw_fixed O P ψ

/-! ## The three endpoint theorems, used through their public FQNs -/

/-- The first endpoint carries the clean-ancilla scope ledger, the corrected
adversary transport and the refutation of the unrestricted reading. -/
theorem query_acceptance_transfer :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (J : Type) [Fintype J] [DecidableEq J]
      (F : Type) (O : F → Matrix I I ℂ) (Acc : F → Finset I) (j₀ : J) (Q : ℕ) (p : ℝ),
      cleanUpperTransport O Acc j₀ Q p ∧
      (∀ (C : Circuit I) (ψ₀ : QState I), IsUnitaryCircuit C → Normalized ψ₀ →
        QueryCount C ≤ Q → (∀ f : F, p ≤ MeasureProb (Run (O f) C ψ₀) (Acc f)) →
        cleanRunTransport O Acc C ψ₀ j₀ (LiftCircuitTo J C) (TensorState ψ₀ (Ket j₀))) ∧
      (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (n : ℕ) (W : Type)
        [Fintype W] [DecidableEq W] [Nonempty W]
        (input : X → Fin n → Bool) (f : X → Bool) (Γ : Matrix X X ℂ) (ε : ℝ)
        (P : ObservedCircuit ((Fin n × Bool) × W)) (ψ : QState ((Fin n × Bool) × W)),
        correctedBridgeAdversaryTransport input f Γ ε P ψ) ∧
      ¬ (unrestrictedAdversaryTransport geInput geF geΓ 0 geP) :=
  Qatlib.Concepts.QueryComplexity.DegreeMethod.clause1_endpoint

/-- The second endpoint carries the general no-baseline phase→bit impossibility
and the general value readout law. -/
theorem phase_to_bit_without_baseline :
    (∀ (I : Type) [Fintype I] [DecidableEq I], ∀ (θ : I → ℝ) (c : ℝ),
      generalNoBaselinePhaseToBit θ c) ∧
    (∀ (X R : Type) [Fintype X] [DecidableEq X] [AddCommGroup R] [Fintype R]
      [DecidableEq R] (v : X → R) (ψ : QState X) (z : R),
      generalValueReadoutLaw v ψ z) := by
  refine ⟨?_, ?_⟩
  · intro I _ _ θ c
    exact (Qatlib.Concepts.QueryComplexity.DegreeMethod.clause2_endpoint I).2.2.2.2.1
      θ c
  · intro X R _ _ _ _ _ v ψ z
    exact Qatlib.Concepts.QueryComplexity.DegreeMethod.generalValueReadoutLaw_fixed
      v ψ z

/-- The third endpoint carries the corrected hybrid bound and the finite
stopping law. -/
theorem oracle_replacement_error :
    (∀ (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
      (O O' : Matrix K K ℂ) (C : Circuit K) (ψ : QState K) (Q : ℕ),
      unitaryHybridDistance O O' C ψ Q) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (O : Matrix I I ℂ)
      (P : ObservedCircuit I) (ψ : QState I), truncatedTailLaw O P ψ) := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _ O O' C ψ Q
    exact Qatlib.Concepts.QueryComplexity.DegreeMethod.clause3_endpoint.1 K O O' C ψ Q
  · intro I _ _ O P ψ
    exact Qatlib.Concepts.QueryComplexity.DegreeMethod.clause3_endpoint.2.2.1 I O P ψ

end Tests.QuerySpaceExtensionsCompletionRegression
