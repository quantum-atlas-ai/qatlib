/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair
public import Qatlib.Papers.GroverSearch96.MainResults.LocalImplementation
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

-- Use the compiler’s internal embedding proof without exposing it in this interface.
import all Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.ReflectionCompile.LocalPreparedAmplification

@[expose] public section

/-!
# Arbitrary search amplitudes on addressed qubits

For arXiv:quant-ph/9807027v2, p. 2, transport the marked and
unmarked amplitudes along a bijection with a register. The local
amplification blocks act directly on that input. No Hadamard layer
prepares a new initial distribution. The clean-workspace reflection
uses the sign convention that realizes the positive mean inversion.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.AddressedSearch

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Papers.GroverSearch96.MainResults
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

variable {r m n : ℕ} (e : (Fin r ⊕ Fin m) ≃ Reg n)

/-- The register addresses corresponding to the marked part. -/
def marked (e : (Fin r ⊕ Fin m) ≃ Reg n) : Finset (Reg n) :=
  (arbitraryMarkedEvent r m).map e.toEmbedding

/-- Power-of-two size suffices for an address assignment. -/
theorem address_exists (h : r + m = 2 ^ n) : Nonempty ((Fin r ⊕ Fin m) ≃ Reg n) := by
  apply Fintype.card_eq.mp
  simpa only [Fintype.card_sum, Fintype.card_fin, card_reg] using h

/-- Relabeling marks exactly the specified addresses. -/
theorem phase_relabel : relabelGate e (arbitraryPhaseOracle r m) = SetOracle (marked e) := by
  ext i j
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  simp only [relabelGate, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    arbitraryPhaseOracle, SetOracle, PhaseOracle, diagonal_apply, e.injective.eq_iff]
  by_cases h : u = v
  · subst v
    cases u <;> simp [marked, arbitraryMarkedEvent, Finset.mem_map]
  · simp [h]

/-- The same address assignment transports the mean inversion. -/
theorem diffusion_relabel : relabelGate e (arbitraryDiffusion r m) = Diffusion (Reg n) := by
  have hN : Fintype.card (Reg n) = r + m := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ext i j
  simp only [relabelGate, reindex_apply, submatrix_apply, arbitraryDiffusion,
    of_apply, Diffusion, AverageProjection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    one_apply, hN, e.symm.injective.eq_iff]

/-- Transport of all queries and diffusions, before decomposing the gates. -/
theorem data_run (x : Amps r m) (t : ℕ) :
    Run (SetOracle (marked e)) (GroverCircuit (Reg n) t) (relabelState e (joinSearchAmps x)) =
      relabelState e (Run (arbitraryPhaseOracle r m) (RepeatCircuit (arbitraryIteration r m) t)
        (joinSearchAmps x)) := by
  have h := (run_relabelCircuit_readout e (arbitraryPhaseOracle r m)
    (RepeatCircuit (arbitraryIteration r m) t) (joinSearchAmps x) (arbitraryMarkedEvent r m)).1
  rw [phase_relabel, (relabelCircuit_composition_laws e _ [] t).2] at h
  simpa only [arbitraryIteration, relabelCircuit_query, relabelCircuit_gate,
    relabelCircuit_nil, diffusion_relabel, GroverCircuit, GroverStep] using h

/-- Repeat the physical oracle and local reflection blocks without any
state preparation prefix. -/
def blocks (n t : ℕ) : Circuit (Reg (n + (n - 1))) :=
  RepeatCircuit (localPreparedAABlock n (localHadamardReflectionSteps n)) t

/-- Physical execution starts with the supplied data and zero workspace. -/
def output (e : (Fin r ⊕ Fin m) ≃ Reg n) (x : Amps r m) (t : ℕ) :
    QState (Reg (n + (n - 1))) :=
  Run (reflectionLift n (SetOracle (marked e))) (blocks n t)
    (reflectionEmbed n (relabelState e (joinSearchAmps x)))

/-- The data program is lifted without a preparation prefix, even for a
partition containing an empty part. -/
theorem output_data (x : Amps r m) (t : ℕ) :
    output e x t = reflectionEmbed n (Run (SetOracle (marked e)) (GroverCircuit (Reg n) t)
      (relabelState e (joinSearchAmps x))) := by
  have h := localPreparedAARepeat_embed n t (localHadamardReflectionSteps n)
    (localHadamardReflectionSteps_legal n) (marked e) (relabelState e (joinSearchAmps x))
  rw [prepared_mark_eq_source_oracle, localHadamardReflectionSteps_matrix,
    source_hadamard_adjoint] at h
  have hz := zero_ket_reflection_eq_source n
  change ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket
    (fun _ : Fin n => false))) = _ at hz
  rw [hz] at h
  change output e x t = reflectionEmbed n (Run (SetOracle (marked e)) (ExpandedCircuit n t)
    (relabelState e (joinSearchAmps x))) at h
  rw [run_expandedCircuit] at h
  exact h

/-- All work wires are restored and all data amplitudes agree exactly
with the pair of source recurrences. -/
theorem blocks_run (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (t : ℕ) :
    output e x t = reflectionEmbed n (relabelState e (joinSearchAmps (orbit x t))) := by
  rw [output_data, data_run, run_arbitrary_iterations hr hm]

/-- The output event inspects only the data component of the register. -/
def hits (e : (Fin r ⊕ Fin m) ≃ Reg n) : Finset (Reg (n + (n - 1))) :=
  Finset.univ.filter fun z => (reflectionSplit n z).1 ∈ marked e

/-- The actual local program gives the readout used by the unknown-phase
and known-mean cost theorems at every integer time. -/
theorem readout (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) (t : ℕ) :
    MeasureProb (output e x t) (hits e) = read x t := by
  rw [blocks_run e hr hm, hits, measure_clean_embed, marked, measureProb_relabelState,
    joined_marked_probability, (read_cost hr hm x t).1]

/-- The physical word has exactly one phase query per iteration and a
linear number of local gates per iteration. -/
theorem block_cost (n t : ℕ) :
    QueryCount (blocks n t) = t ∧ GateCount (blocks n t) = t * (2 * n + localReflectionCost n) ∧
      GateCount (blocks n t) ≤ 34 * t * n ∧ IsUnitaryCircuit (blocks n t) := by
  have hu := localPreparedAACircuit_unitary n t _ (localHadamardReflectionSteps_legal n)
  rw [localPreparedAACircuit, isUnitaryCircuit_append] at hu
  have hq : QueryCount (blocks n t) = t := by
    simp [blocks, localPreparedAABlock, queryCount_repeatCircuit, queryCount_append,
      queryCount_reflectionCompile]
  have hg : GateCount (blocks n t) = t * (2 * n + localReflectionCost n) := by
    simp only [blocks, localPreparedAABlock, gateCount_repeatCircuit, gateCount_append,
      gateCount_reflectionCompile, gateCount_query, gateCount_nil, List.length_map,
      reflectionAdjoint_length, localZeroReflectionSteps_length,
      localHadamardReflectionSteps_length]
    ring
  refine ⟨hq,hg,?_,hu.2⟩
  have hc : localReflectionCost n ≤ 32 * n := by
    unfold localReflectionCost
    split_ifs <;> omega
  rw [hg]
  exact (Nat.mul_le_mul_left t (Nat.add_le_add_left hc (2 * n))).trans_eq (by ring)

end Qatlib.Papers.GroverArbAmp98.MainResults.AddressedSearch
