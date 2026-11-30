/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ChoiKraus.ChoiKrausChar.ChoiKrausCorrected
public import QatlibTests.BarencoSharpCompletionRegression
public import QatlibTests.BarencoImplementationRemainderRegression

@[expose] public section


/-!
# Regression Coverage for Channel Structure Characterizations

Collects the channel-structure characterizations as propositions and discharges them: complete positivity through the Choi matrix and bounded Kraus forms including degenerate dimensions, Stinespring dilation, Naimark extension, and the twirling channel.
-/
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
set_option autoImplicit false
open Matrix
open scoped ComplexOrder BigOperators
namespace Tests.ChannelStructureRegression

def ChoiKrausCharacterization : Prop :=
∀ (D E : ℕ) (T : Operator D →ₗ[ℂ] Operator E),
    (CompletelyPositive T ↔ (ChoiMatrix T).PosSemidef) ∧
    (CompletelyPositive T ↔
      ∃ (n : ℕ) (K : Fin n → Matrix (Fin E) (Fin D) ℂ), KrausForm T K ∧ n ≤ D * E) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix (Fin E) (Fin D) ℂ),
      KrausForm T K → (TracePreserving T ↔ KrausComplete K)) ∧
    ((CompletelyPositive T ∧ TracePreserving T) ↔
      ∃ (n : ℕ) (K : Fin n → Matrix (Fin E) (Fin D) ℂ),
        KrausForm T K ∧ KrausComplete K ∧ n ≤ D * E) ∧
    (D = 0 → CompletelyPositive T ∧ TracePreserving T) ∧
    (E = 0 → (TracePreserving T ↔ D = 0)) ∧
    ((∃ Q : QuantumChannel D E, Q.map = T) ↔ CompletelyPositive T ∧ TracePreserving T) ∧
    (CompletelyPositive T ↔ MatrixMap.IsCompletelyPositive T) ∧
    (TracePreserving T ↔ MatrixMap.IsTracePreserving T) ∧
    ((ChoiMatrix T).PosSemidef ↔ (MatrixMap.choi_matrix T).PosSemidef) ∧
    (∀ Q : QuantumChannel D E,
      (ChoiMatrix Q.map).PosSemidef ∧
      ∃ (n : ℕ) (K : Fin n → Matrix (Fin E) (Fin D) ℂ),
        KrausForm Q.map K ∧ KrausComplete K ∧ n ≤ D * E) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix (Fin E) (Fin D) ℂ), KrausComplete K →
      ∃ Q : QuantumChannel D E,
        KrausForm Q.map K ∧
        MatrixMap.IsCompletelyPositive Q.map ∧ MatrixMap.IsTracePreserving Q.map)
example : ChoiKrausCharacterization := Qatlib.Concepts.ChoiKraus.ChoiKrausChar.choiKrausCorrected
#print axioms Qatlib.Concepts.ChoiKraus.ChoiKrausChar.choiKrausCorrected

def StinespringDilationAndUnitaryCompletion : Prop :=
(∀ (D E : ℕ) (T : QuantumChannel D E),
      ∃ (env : ℕ) (V : Matrix (Fin E × Fin env) (Fin D) ℂ),
        env ≤ D * E ∧
        StinespringDilation T.map env V ∧
        CleanEnvUnitaryCompletion V) ∧
    (∀ D : ℕ, ∃ V : Matrix (Fin D × Fin 1) (Fin D) ℂ,
        StinespringDilation (QuantumChannel.id D).map 1 V ∧
        CleanEnvUnitaryCompletion V) ∧
    (∃ (T : QuantumChannel 2 2) (V : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ),
        (∀ ρ : Operator 2, T.map ρ = Matrix.trace ρ • (Matrix.diagonal ![1, 0])) ∧
        StinespringDilation T.map 2 V ∧
        CleanEnvUnitaryCompletion V ∧
        ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, IsUnitaryMatrix U ∧
          ∀ ρ : Operator 2, T.map ρ = U * ρ * U.conjTranspose)
example : StinespringDilationAndUnitaryCompletion := Qatlib.Concepts.ChannelTheory.Stinespring.g2
#print axioms Qatlib.Concepts.ChannelTheory.Stinespring.g2

def NaimarkDilationAndPostMeasurement : Prop :=
(∀ (D : ℕ) (O : Type) (_ : Fintype O) (_ : DecidableEq O) (Λ : POVM O (Fin D)),
    ∃ (m : ℕ) (V : Matrix (Fin D × Fin m) (Fin D) ℂ)
      (P : O → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ),
      m ≤ Fintype.card O ∧
      NaimarkDilation Λ m V P ∧
      (∀ ψ : Fin D → ℂ, Normalized ψ → ∀ o : O,
        normSqVec (P o *ᵥ (V *ᵥ ψ)) = EffectStat ((Λ.mats o).mat) (outerProduct ψ)) ∧
      (∀ (R : ℕ) (X : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) (o : O),
        Matrix.trace (refLeft (P o) R * refIsometryImage V R X)
          = Matrix.trace (refLeft ((Λ.mats o).mat) R * X)) ∧
      (∀ (ρ : Operator D) (o : O),
        PartialTrace (P o * (V * ρ * V.conjTranspose) * P o)
          = (Instrument.ofPOVM Λ).branch o ρ) ∧
      (∀ (ρ : Operator D) (o : O),
        instrumentProb (Instrument.ofPOVM Λ) ρ o = EffectStat ((Λ.mats o).mat) ρ) ∧
      (∀ o : O, (Λ.mats o).mat = 0 →
        (Instrument.ofPOVM Λ).branch o = 0 ∧
        ∀ ψ : Fin D → ℂ, normSqVec (P o *ᵥ (V *ᵥ ψ)) = 0)) ∧
  (∀ (D : ℕ) (S : Finset (Fin D)) (ψ : QState (Fin D)),
      0 < MeasureProb ψ S →
        outerProduct (PostMeasure ψ S)
          = (((MeasureProb ψ S : ℝ) : ℂ)⁻¹) • (Projector S * outerProduct ψ * Projector S)) ∧
  (∀ (D : ℕ) (S : Finset (Fin D)) (ψ : QState (Fin D)),
      MeasureProb ψ S = 0 →
        PostMeasure ψ S = 0 ∧ Projector S * outerProduct ψ * Projector S = 0) ∧
  (∃ (I₁ I₂ : Instrument (Fin 1) 2 2) (ρ : Operator 2) (o : Fin 1),
      (∀ (ρ' : Operator 2) (o' : Fin 1),
        instrumentProb I₁ ρ' o' = instrumentProb I₂ ρ' o') ∧
      I₁.branch o ρ ≠ I₂.branch o ρ)
example : NaimarkDilationAndPostMeasurement := Qatlib.Concepts.ChannelTheory.Naimark.g3
#print axioms Qatlib.Concepts.ChannelTheory.Naimark.g3

def TwirlingAndQubitDesigns : Prop :=
(∀ (D : ℕ) (G : Type) (_ : Fintype G) (_ : Group G) (U : G → Operator D),
      IsUnitaryRep U →
      CompletelyPositive (FamilyTwirl U) ∧ TracePreserving (FamilyTwirl U) ∧
      (∀ ρ : Operator D, FamilyTwirl U (FamilyTwirl U ρ) = FamilyTwirl U ρ) ∧
      (∀ (g : G) (ρ : Operator D),
        FamilyTwirl U (U g * ρ * (U g).conjTranspose) = FamilyTwirl U ρ)) ∧
    (∀ ρ : Operator 2, FamilyTwirl pauliFourFamily ρ = (Matrix.trace ρ * (2 : ℂ)⁻¹) • 1) ∧
    (∀ (D : ℕ) (H : HaarUnitaryMeasure D),
      CPTPFunction (HaarTwirl H) ∧
      (∀ ρ : Operator D, HaarTwirl H (HaarTwirl H ρ) = HaarTwirl H ρ) ∧
      (∀ (W ρ : Operator D), IsUnitaryMatrix W →
        HaarTwirl H (W * ρ * W.conjTranspose) = HaarTwirl H ρ) ∧
      HaarProjectionFormula H) ∧
    (∃ f : Fin 24 → Operator 2, QubitTwoDesignMoments f) ∧
    (∀ (J : Type) (_ : Fintype J) (prob : J → ℝ) (Uf : J → Operator 2),
      ¬ QubitSecondMomentUnboundaried prob Uf)
example : TwirlingAndQubitDesigns := Qatlib.Concepts.ChannelTheory.TwirlChannel.g4
#print axioms Qatlib.Concepts.ChannelTheory.TwirlChannel.g4

end Tests.ChannelStructureRegression
