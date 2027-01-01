/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.PauliFactors
import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation

/-!
# Local Z fields

The on-site terms in Eqs. (52)–(54) and (59) of [GroundDBrak24] are
single-qubit rotations. This module keeps the last site's field even for
an open chain. Each site uses two signed phase pulses and no pair gates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.ZField

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl (source_wireGate_commute)
open BondMatrices SegmentProgram BondEdges PauliBond PauliFactors

variable {n : ℕ}

private def wireHom (a : Fin n) : Qubit →ₐ[ℂ] RegOp n :=
  AlgHom.ofLinearMap {
    toFun := wireGate n a
    map_add' := by
      intro U V
      ext x y
      simp only [Matrix.add_apply, wireGate_apply]
      split <;> simp
    map_smul' := by
      intro c U
      ext x y
      simp only [RingHom.id_apply, Matrix.smul_apply, wireGate_apply]
      split <;> simp
  } (wireGate_one n a) (fun U V => (wireGate_mul n a U V).symm)

/-- Evolving a Hamiltonian on an addressed qubit leaves the spectators
untouched, including when the register consists of a single qubit. -/
theorem wire_evolution (i : Fin n) (A : Qubit) (t : ℝ) :
    HamiltonianEvolution (wireGate n i A) t = wireGate n i (HamiltonianEvolution A t) := by
  change HamiltonianEvolution (wireHom i A) t = wireHom i (HamiltonianEvolution A t)
  unfold HamiltonianEvolution
  rw [← map_smul]
  let : NormedAlgebra ℚ Qubit := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (wireHom i)
    (wireHom i).toLinearMap.continuous_of_finiteDimensional _).symm

/-- The same-axis Z operators commute even at coincident sites. -/
theorem z_commute (i j : Fin n) : Commute (wireGate n i PauliZ) (wireGate n j PauliZ) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  · exact source_wireGate_commute i j h _ _

/-- A signed local Z rotation with phase on each computational state. -/
def localPulses (i : Fin n) (t : ℝ) : List (Pulse n) :=
  [.rz i t, .x i, .rz i (-t), .x i]

/-- The local field costs two signed phase gates and zero CNOTs. -/
theorem local_execution (i : Fin n) (c t : ℝ) :
    angles (localPulses i (c*t)) = [c*t, -(c*t)] ∧
    Realizes ((localPulses i (c*t)).map emit) 0
      (HamiltonianEvolution ((c : ℂ) • wireGate n i PauliZ) t) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [localPulses, emit, reflectionLegal, reflectionGateLegal, rz_unitary, pauliX_unitary]
  · rw [scaled_evolution, wire_evolution, z_pulse_exact]
    simp only [localPulses, List.map_cons, List.map_nil, emit, reflectionProgramMatrix,
      reflectionGateMatrix, one_mul, wireGate_mul]

/-- A site-dependent field, with one coefficient for every site. -/
def field (B : Fin n → ℝ) : RegOp n := ∑ i, (B i : ℂ) • wireGate n i PauliZ

/-- Hermiticity of the physical field Hamiltonian. -/
theorem field_hermitian (B : Fin n → ℝ) : (field B).IsHermitian := by
  unfold IsHermitian field
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul, wireGate_conjTranspose, pauliZ_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

/-- The norm of the field is bounded by the sum of absolute field strengths. -/
theorem field_norm_le (B : Fin n → ℝ) : ‖field B‖ ≤ ∑ i, |B i| := by
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    CStarRing.norm_of_mem_unitary (wireGate_unitary n i _ pauliZ_unitary), mul_one]

/-- All local field pulses in chronological order. -/
def fieldPulses (B : Fin n → ℝ) (t : ℝ) : List (Pulse n) :=
  (List.ofFn fun i => localPulses i (B i * t)).reverse.flatten

/-- The exact table has two phase instructions for each site. -/
theorem field_angles (B : Fin n → ℝ) (t : ℝ) :
    (angles (fieldPulses B t)).length = n * 2 := by
  unfold fieldPulses angles
  rw [List.filterMap_flatten, List.length_flatten, List.map_reverse, List.map_reverse,
    List.sum_reverse, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  change (∑ _ : Fin n, 2) = n * 2
  simp

/-- Every Z field has an exact program without entangling gates. -/
theorem field_execution (B : Fin n → ℝ) (t : ℝ) :
    Realizes ((fieldPulses B t).map emit) 0 (HamiltonianEvolution (field B) t) := by
  let H (i : Fin n) := (B i : ℂ) • wireGate n i PauliZ
  have h := ordered_spec (fun i => (localPulses i (B i*t)).map emit)
    (fun i => HamiltonianEvolution (H i) t) (fun i => (local_execution i (B i) t).2)
  rw [mul_zero, commuting_product H
    (fun i j _ => ((z_commute i j).smul_left _).smul_right _)] at h
  rw [fieldPulses, List.map_flatten, List.map_reverse, List.map_ofFn]
  exact h

end Qatlib.Papers.GroundDBrak24.MainResults.ZField
