/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ClusterPatterns.ClusterCompile.MeasurementPatterns

@[expose] public section


/-!
# Cluster Measurement Patterns Regression

Examples verify measurement patterns on a seven-slot cluster graph with six real measurements shared by two local gates: arbitrary history masses come from set cardinalities, non-empty postselection recovers the same reference channel on entangled four-dimensional inputs, and empty histories sum to zero without fabricated normalization.
-/
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.InstrumentCore.PatternCompile
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ClusterPatterns.ClusterCompile
open Qatlib.Concepts.ClusterPatterns.PauliNetwork Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
noncomputable section

namespace Tests.DevMeasurementPatternsRegression

open Matrix
open scoped Classical BigOperators ComplexOrder

/-- An independent full-statement consumer: all histories, arbitrary references,
the CP instrument, and all resources verified simultaneously. -/
example : ∀ (n : ℕ) (gs : List (ReflectionGate n)), reflectionLegal gs →
    let G := mbqcGraphWord gs
    let a := (mbqcLocalCounts gs).1
    let b := (mbqcLocalCounts gs).2
    (mbqcCompiledWord gs).length = 4*a+3*b ∧
    List.ofFn G = mbqcCompiledWord gs ∧ networkLegal (List.ofFn G) ∧
    networkCounts (List.ofFn G) = (4*a+2*b,b) ∧ ‖mbqcLocalScalar gs‖ = 1 ∧
    networkLogicalMatrix (List.ofFn G) = mbqcLocalScalar gs • mbqcLogicalMatrix gs ∧
    (∀ (R : ℕ) (h : GraphHistory G)
      (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ),
      graphActualReference true G h R X = (1/2 : ℂ)^(4*a+2*b) •
        (TensorGate (mbqcLogicalMatrix gs) (1 : Operator R)*X*
          (TensorGate (mbqcLogicalMatrix gs) (1 : Operator R))ᴴ)) ∧
    (∃ I : Instrument (GraphHistory G) (2^n) (2^n),
      (∀ h ρ, I.branch h ρ = graphActualBranch true G h ρ) ∧
      (∀ ρ : Operator (2^n), IsDensityOperator ρ → ∀ h,
        instrumentProb I ρ h = (1/2 : ℝ)^(4*a+2*b)) ∧
      ∀ (R : ℕ) (X : Matrix (Fin (2^n) × Fin R) (Fin (2^n) × Fin R) ℂ),
        (∑ h : GraphHistory G, graphActualReference true G h R X) =
          TensorGate (mbqcLogicalMatrix gs) (1 : Operator R)*X*
            (TensorGate (mbqcLogicalMatrix gs) (1 : Operator R))ᴴ) ∧
    ∀ h : GraphHistory G,
      (graphProgramLeaf true G h).accepted = true ∧ (graphProgramLeaf true G h).queries = 0 ∧
      (graphProgramLeaf true G h).gates = 16*a+10*b+frameCorrectionCost (graphFinalFrame G h) ∧
      (graphProgramLeaf true G h).gates ≤ 16*a+10*b+2*n ∧
      (graphProgramLeaf true G h).measurements = 4*a+2*b ∧ (graphMessage G h).length = 4*a+2*b :=
  universalLocalGraphCompilation_answer

private def hCnotWord : List (ReflectionGate 2) := [.inl (0, Hadamard), .inr (0,1)]

private theorem hCnot_legal : reflectionLegal hCnotWord := by
  intro g hg
  simp only [hCnotWord, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact hadamard_unitary
  · change (0 : Fin 2) ≠ 1
    exact Fin.zero_ne_one

private def zeroHistory : GraphHistory (mbqcGraphWord hCnotWord) :=
  ⟨fun _ => false, fun _ _ => rfl⟩

/-- The two local gates share the seven-slot graph, with six actual
measurements, rather than substituting another hand-written Bell graph. -/
example : (mbqcCompiledWord hCnotWord).length = 7 := by
  simpa [hCnotWord, mbqcLocalCounts] using mbqcCompiledWord_length hCnotWord

private theorem wires : graphWireCount (mbqcGraphWord hCnotWord) = 6 := by
  obtain ⟨_, _, _, hc, _, _, _, _, _⟩ := universalLocalGraphCompilation_answer 2 hCnotWord hCnot_legal
  have h := congrArg Prod.fst hc
  simpa [graphWireCount, hCnotWord, mbqcLocalCounts] using h

example : Fintype.card (GraphHistory (mbqcGraphWord hCnotWord)) = 64 := by
  rw [graphHistory_card, wires]
  norm_num

example (h : GraphHistory (mbqcGraphWord hCnotWord)) :
    (graphProgramLeaf true (mbqcGraphWord hCnotWord) h).accepted = true ∧
    (graphProgramLeaf true (mbqcGraphWord hCnotWord) h).queries = 0 ∧
    (graphProgramLeaf true (mbqcGraphWord hCnotWord) h).gates =
      26 + frameCorrectionCost (graphFinalFrame (mbqcGraphWord hCnotWord) h) ∧
    (graphProgramLeaf true (mbqcGraphWord hCnotWord) h).gates ≤ 30 ∧
    (graphProgramLeaf true (mbqcGraphWord hCnotWord) h).measurements = 6 ∧
    (graphMessage (mbqcGraphWord hCnotWord) h).length = 6 := by
  obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := universalLocalGraphCompilation_answer 2 hCnotWord hCnot_legal
  simpa [hCnotWord, mbqcLocalCounts] using hr h

/-- The event masses of arbitrary histories of the same actual instrument, derived
from set cardinalities. -/
example : ∃ I : Instrument (GraphHistory (mbqcGraphWord hCnotWord)) 4 4,
    (∀ h ρ, I.branch h ρ = graphActualBranch true (mbqcGraphWord hCnotWord) h ρ) ∧
    ∀ ρ : Operator 4, IsDensityOperator ρ → ∀ S : Finset (GraphHistory (mbqcGraphWord hCnotWord)),
      (∑ h ∈ S, instrumentProb I ρ h) = (S.card : ℝ)/64 := by
  obtain ⟨I, hb, hp, _⟩ := reflection_graph_instrument_subset_mass_and_output hCnotWord hCnot_legal
  refine ⟨I, hb, ?_⟩
  intro ρ hρ S
  have h := hp ρ hρ S
  norm_num [hCnotWord, mbqcLocalCounts] at h
  simpa only [div_eq_mul_inv, one_mul] using h

/-- Arbitrary references and any nonempty postselection recover the same reference
channel; here a single genuine history is consumed. -/
private theorem singleton_reference (R : ℕ)
    (X : Matrix (Fin 4 × Fin R) (Fin 4 × Fin R) ℂ) :
    (64 : ℂ) • graphActualReference true (mbqcGraphWord hCnotWord) zeroHistory R X =
      referenceOutput hCnotWord R X := by
  have h := conditional_reference hCnotWord hCnot_legal {zeroHistory}
    (Finset.singleton_nonempty _) R X
  norm_num [hCnotWord, mbqcLocalCounts] at h
  exact h

/-- Off-diagonal entanglement terms are preserved between the four-dimensional
system and the four-dimensional reference; the reference is not restricted to
separable inputs. -/
private def entangled : QState (Fin 4 × Fin 4) := fun ij => if ij.1 = ij.2 then 1/2 else 0

private theorem entangled_normalized : Normalized entangled := by
  unfold Normalized
  rw [Fintype.sum_prod_type]
  have hf (i : Fin 4) : (∑ j : Fin 4, ‖entangled (i,j)‖^2) = 1/4 := by
    rw [Finset.sum_eq_single i]
    · norm_num [entangled]
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp only [entangled, ite_eq_right hij, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hf]
  norm_num

example : (outerProduct entangled).PosSemidef ∧ Matrix.trace (outerProduct entangled) = 1 :=
  outerProduct_density entangled_normalized

example : (64 : ℂ) • graphActualReference true (mbqcGraphWord hCnotWord) zeroHistory 4
    (outerProduct entangled) = referenceOutput hCnotWord 4 (outerProduct entangled) :=
  singleton_reference 4 (outerProduct entangled)

example : outerProduct entangled (0,0) (1,1) = (1/4 : ℂ) := by
  norm_num [outerProduct, entangled, map_inv₀, map_ofNat]

/-- The matrix sum over the empty history event is zero, with no undefined
conditional normalization. -/
example (R : ℕ) (X : Matrix (Fin 4 × Fin R) (Fin 4 × Fin R) ℂ) :
    (∑ h ∈ (∅ : Finset (GraphHistory (mbqcGraphWord hCnotWord))),
      graphActualReference true (mbqcGraphWord hCnotWord) h R X) = 0 := by simp

#print axioms Qatlib.Concepts.ClusterPatterns.ClusterCompile.universalLocalGraphCompilation_answer
#print axioms Qatlib.Concepts.ClusterPatterns.ClusterCompile.reflection_graph_instrument_subset_mass_and_output
#print axioms Qatlib.Concepts.ClusterPatterns.ClusterCompile.conditional_reference

end Tests.DevMeasurementPatternsRegression
