/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.PauliBond
public import Qatlib.Papers.GroundDBrak24.MainResults.CzAccounting
public import Qatlib.Concepts.Circuit.Synthesis.UnitaryApprox.RotationGates.SignedRotations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual addressed beam-splitter circuit

The two-site matrices of Eq. (34) in [GroundDBrak24] are given in the
real basis `00,01,10,11`. Relabeling and casting intertwine their products
with the complex register program. The two local `ry` angles are `θ,−θ`
in the convention where the entries are cosines and sines of half angles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.AddressedRbs

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Concepts.UnitaryApprox.RotationGates (ry ry_unitary ry_apply)
open Qatlib.Papers.ManyBodySim96.MainResults (partitionLift_mul)
open BondMatrices BondEmbedding BondEdges SegmentProgram PauliBond

variable {n : ℕ}

/-- Lexicographic enumeration with the control bit most significant. -/
def pairIndex : (Bool × Bool) ≃ Fin 4 :=
  (boolEquivFin2.prodCongr boolEquivFin2).trans finProdFinEquiv

/-- Complexify and reindex the ordered real beam-splitter matrix. -/
def asBond : Matrix (Fin 4) (Fin 4) ℝ →+* Bond :=
  (Matrix.reindexAlgEquiv ℂ ℂ pairIndex.symm).toRingHom.comp Complex.ofRealHom.mapMatrix

private theorem asBond_entry (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : Bool × Bool) :
    asBond A x y = (A (pairIndex x) (pairIndex y) : ℂ) := rfl

private theorem pair_cases :
    pairIndex (false,false) = 0 ∧ pairIndex (false,true) = 1 ∧
    pairIndex (true,false) = 2 ∧ pairIndex (true,true) = 3 := ⟨rfl,rfl,rfl,rfl⟩

private theorem asBond_h :
    asBond RbsCompilation.hadamardPair = Hadamard ⊗ₖ Hadamard := by
  obtain ⟨h0,h1,h2,h3⟩ := pair_cases
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [asBond_entry, h0, h1, h2, h3, RbsCompilation.hadamardPair, Hadamard] <;>
    ring_nf <;> norm_num [sqrt2_sq]

private theorem asBond_cz : asBond RbsCompilation.controlledZ = cz := by
  obtain ⟨h0,h1,h2,h3⟩ := pair_cases
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [asBond_entry, h0, h1, h2, h3, RbsCompilation.controlledZ, cz]

private theorem asBond_rot (θ : ℝ) :
    asBond (RbsCompilation.oppositeRotations (Real.cos (θ/2)) (Real.sin (θ/2))) =
      ry θ ⊗ₖ ry (-θ) := by
  obtain ⟨h0,h1,h2,h3⟩ := pair_cases
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [asBond_entry, h0, h1, h2, h3, RbsCompilation.oppositeRotations, ry_apply,
      neg_div]

/-- The addressed gate factors recover the exact real matrix of Eq. (34). -/
theorem asBond_beam (θ : ℝ) :
    asBond (RbsCompilation.beamSplitter θ) =
      (Hadamard ⊗ₖ Hadamard) * cz * (ry θ ⊗ₖ ry (-θ)) * cz *
        (Hadamard ⊗ₖ Hadamard) := by
  rw [← RbsCompilation.stages_implement_beam_splitter]
  simp only [RbsCompilation.stages, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    RbsCompilation.stageMatrix, map_mul, asBond_h, asBond_cz, asBond_rot, mul_assoc]

/-- Controlled Z expressed using a single addressed CNOT. -/
def czWord (e : Edge n) : List (ReflectionGate n) :=
  [.inl (e.b,Hadamard), .inr (e.a,e.b), .inl (e.b,Hadamard)]

/-- The change of basis on the target restores the controlled phase. -/
theorem cz_execution (e : Edge n) :
    Realizes (czWord e) 1 (partitionLift (splitPair e.distinct) cz) := by
  refine ⟨by simp [czWord, reflectionLegal, reflectionGateLegal, hadamard_unitary,
    e.distinct], rfl, ?_⟩
  rw [← cz_from_cnot, partitionLift_mul, partitionLift_mul, pair_second, pair_cnot]
  simp [czWord, reflectionProgramMatrix, reflectionGateMatrix]

/-- Addressed beam splitter, preserving the source's five stages. -/
def beamWord (e : Edge n) (θ : ℝ) : List (ReflectionGate n) :=
  basisWord e Hadamard Hadamard ++ czWord e ++ basisWord e (ry θ) (ry (-θ)) ++
    czWord e ++ basisWord e Hadamard Hadamard

/-- The addressed two-CNOT circuit has exactly the action of the original
real beam splitter, with identity on all spectator qubits. -/
theorem beam_execution (e : Edge n) (θ : ℝ) :
    Realizes (beamWord e θ) 2
      (partitionLift (splitPair e.distinct) (asBond (RbsCompilation.beamSplitter θ))) := by
  have hh := basis_spec e hadamard_unitary hadamard_unitary
  have hz := cz_execution e
  have hr := basis_spec e (ry_unitary θ) (ry_unitary (-θ))
  have hw := (((hh.append hz).append hr).append hz).append hh
  refine ⟨hw.1,hw.2.1,hw.2.2.trans ?_⟩
  simp only [asBond_beam, partitionLift_mul, mul_assoc]

end Qatlib.Papers.GroundDBrak24.MainResults.AddressedRbs
