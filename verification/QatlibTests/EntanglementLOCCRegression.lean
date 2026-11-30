/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.EntanglementLOCCCoreRegression
public import Qatlib.Concepts.Entanglement.Separability.EntanglementGeneralLocc
public import Qatlib.Papers.QShannonWilde11.MainResults.Entanglement
public import Qatlib.Papers.QShannonWilde11.MainResults.EntanglementDefs

@[expose] public section

open QatlibTests.EntanglementLOCCCoreRegression.Tests.EntanglementLOCCRegression
open QatlibTests.EntanglementLOCCCoreRegression
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Concepts.Entanglement.Separability
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QShannonWilde11.MainResults

/-! Strict consumer of the entanglement construction package.

The earlier regression module `QatlibTests.EntanglementLOCCCoreRegression` is
kept as the imported baseline: this file adds the *general* (non-diagonal) local
instrument, the second-factor no-signaling statement, the branch data, the
second-factor feedback and the negativity criterion.

Import wiring alone is not evidence: every clause below is proved here from the
construction module and checked against the axiom whitelist. -/
set_option autoImplicit false

noncomputable section

namespace Tests.EntanglementLOCCRegression

open scoped BigOperators ComplexOrder

variable {D E n : ℕ}

/-- **The general-instrument part.**  The no-signaling statement for a general
one-sided Kraus instrument, the branch data of such an instrument, the
completeness consequence on the Born masses, the second-factor marginal and
its feedback, and the negativity criterion for separability. -/
def KrausInstrumentMarginalAndFeedback (D E n : ℕ) : Prop :=
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n) (b c : Fin E),
      secondMarginal (krausAverageState ψ K) b c = secondMarginalState ψ b c) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n) (i : Fin n),
      krausBranchReduced ψ K i
        = (K.op i) * PartialTrace (outerProduct ψ) * (K.op i).conjTranspose) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n) (i : Fin n),
      0 ≤ krausBranchMass ψ K i ∧
      krausBranchMass ψ K i = (Matrix.trace (krausBranchReduced ψ K i)).re) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n) (_hψ : Normalized ψ),
      (∑ i, krausBranchMass ψ K i) = 1) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n) (i : Fin n),
      krausBranchMass ψ K i = 0 ↔ ∀ j, krausBranch ψ K i j = 0) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (K : KrausInstrument D n),
      PartialTrace (krausAverageState ψ K)
        = ∑ i, (K.op i) * PartialTrace (outerProduct ψ) * (K.op i).conjTranspose) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (_hψ : Normalized ψ),
      Matrix.trace (secondMarginalState ψ) = 1) ∧
  (∀ (ψ : QState (Fin D × Fin E)) (_hψ : Normalized ψ),
      PartialTrace (outerProduct (feedbackState ψ)) = PartialTrace (outerProduct ψ)) ∧
  (∀ (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : ρ.IsHermitian),
      0 ≤ negativity ρ hρ) ∧
  (∀ (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : ρ.IsHermitian)
      (_hsep : Qatlib.Concepts.FiniteLocc.LOCCProgram.IsSeparableState ρ), negativity ρ hρ = 0)

/-- **The general-instrument part, in full generality.** -/
example (D E n : ℕ) : KrausInstrumentMarginalAndFeedback D E n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ K b c
    exact secondMarginal_krausAverageState ψ K b c
  · intro ψ K i
    exact krausBranchReduced_eq ψ K i
  · intro ψ K i
    exact ⟨krausBranchMass_nonneg ψ K i, krausBranchMass_eq_trace ψ K i⟩
  · intro ψ K hψ
    exact krausBranchMass_sum_eq_one ψ K hψ
  · intro ψ K i
    exact krausBranchMass_eq_zero_iff ψ K i
  · intro ψ K
    exact krausAverage_firstMarginal ψ K
  · intro ψ hψ
    exact secondMarginalState_trace ψ hψ
  · intro ψ hψ
    exact feedbackState_firstMarginal ψ hψ
  · intro ρ hρ
    exact negativity_nonneg ρ hρ
  · intro ρ hρ hsep
    exact negativity_of_isSeparableState ρ hρ hsep

/-- **A concrete complete local instrument on the first factor:** the
computational-basis measurement, as a family of Kraus operators. -/
def basisInstrument (D : ℕ) : KrausInstrument D D where
  op := fun i => Matrix.diagonal (fun j => if i = j then (1 : ℂ) else 0)
  hcomplete := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]

/-- **A strict consumer of the general-instrument part.**  For the
computational-basis measurement of the first factor of a normalized bipartite
pure state, the two branch masses are nonnegative and sum to one, and the
no-signaling statement holds on the actual post-measurement state. -/
example (ψ : QState (Fin D × Fin E)) (hψ : Normalized ψ) :
    (∀ i, 0 ≤ krausBranchMass ψ (basisInstrument D) i) ∧
    (∑ i, krausBranchMass ψ (basisInstrument D) i) = 1 ∧
    (∀ b c, secondMarginal (krausAverageState ψ (basisInstrument D)) b c
        = secondMarginalState ψ b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact krausBranchMass_nonneg ψ (basisInstrument D) i
  · exact krausBranchMass_sum_eq_one ψ (basisInstrument D) hψ
  · intro b c
    exact secondMarginal_krausAverageState ψ (basisInstrument D) b c

#print axioms Qatlib.Concepts.Entanglement.Separability.outerProduct_applyGate_matrix
#print axioms Qatlib.Concepts.Entanglement.Separability.sum_mul_ite_one
#print axioms Qatlib.Concepts.Entanglement.Separability.applyGate_tensorLeft_apply
#print axioms Qatlib.Concepts.Entanglement.Separability.secondMarginal_krausBranch
#print axioms Qatlib.Concepts.Entanglement.Separability.krausComplete_pointwise
#print axioms Qatlib.Concepts.Entanglement.Separability.secondMarginal_krausAverageState
#print axioms Qatlib.Concepts.Entanglement.Separability.krausBranchReduced_eq
#print axioms Qatlib.Concepts.Entanglement.Separability.krausBranchMass_eq_trace
#print axioms Qatlib.Concepts.Entanglement.Separability.krausBranchMass_nonneg
#print axioms Qatlib.Concepts.Entanglement.Separability.krausBranchMass_eq_zero_iff
#print axioms Qatlib.Concepts.Entanglement.Separability.krausBranchMass_sum_eq_one
#print axioms Qatlib.Concepts.Entanglement.Separability.krausAverage_firstMarginal
#print axioms Qatlib.Concepts.Entanglement.Separability.secondMarginalState_trace
#print axioms Qatlib.Concepts.Entanglement.Separability.feedbackUnitary_mem
#print axioms Qatlib.Concepts.Entanglement.Separability.feedbackState_firstMarginal
#print axioms Qatlib.Concepts.Entanglement.Separability.negativity_nonneg
#print axioms Qatlib.Concepts.Entanglement.Separability.negativity_of_isSeparableState
#print axioms Qatlib.Concepts.Entanglement.Separability.negativity_of_productState
#print axioms Qatlib.Concepts.Entanglement.Separability.partialTrace_outerProduct_hermitian
#print axioms Qatlib.Concepts.Entanglement.Separability.secondMarginal_hermitian
#print axioms Qatlib.Concepts.Entanglement.Separability.partialTranspose_hermitian


/-! ## The construction layer: the entanglement-witness consumer, the
product-state criterion and the partial-transpose necessary condition. -/

open scoped Matrix

/-- **The entanglement-witness consumer**: the explicit partial-transpose
witness has expectation `-1` on the Bell singlet, and the Bell singlet is
therefore not separable. -/
example :
    (star (Ket (0 : Fin 2 × Fin 2) + Ket (1, 1)) ⬝ᵥ
      (PartialTranspose (outerProduct (bell (true, true))) *ᵥ
        (Ket (0 : Fin 2 × Fin 2) + Ket (1, 1))) = (-1 : ℂ)) ∧
    ¬ IsSeparableState (outerProduct (bell (true, true))) :=
  clause17_witness_certifies

/-- **The product-state criterion.** -/
example (D E : ℕ) (ψ : QState (Fin D × Fin E)) (hψ : Normalized ψ) :
    IsSeparableState (outerProduct ψ) ↔ IsProductState ψ :=
  clause17_product_criterion D E ψ hψ

/-- **The partial transpose is positive on every separable state.** -/
example (D E : ℕ) (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hρ : IsSeparableState ρ) : (PartialTranspose ρ).PosSemidef :=
  clause17_ppt_necessary D E ρ hρ

#print axioms Qatlib.Papers.QShannonWilde11.MainResults.clause17_witness_certifies
end Tests.EntanglementLOCCRegression
