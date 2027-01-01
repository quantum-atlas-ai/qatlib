/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.PauliBond
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Separate Pauli factors for an XXZ interaction

The three Pauli products commute on a fixed bond. The explicit rotation
table therefore gives a second implementation of the same bond evolution
as the fused circuit of Appendix X of [GroundDBrak24]. Its six entanglers
come from three pairs of controlled NOT gates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.PauliFactors

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Papers.ManyBodySim96.MainResults (partitionLift_mul)
open BondEmbedding SegmentProgram BondEdges PauliBond

variable {n : ℕ}

/-- Move a real coefficient of a Hamiltonian into the signed duration. -/
theorem scaled_evolution (H : RegOp n) (c t : ℝ) :
    HamiltonianEvolution ((c : ℂ) • H) t = HamiltonianEvolution H (c * t) := by
  rw [HamiltonianEvolution, HamiltonianEvolution, smul_smul, Complex.ofReal_mul]
  congr 2
  ring

/-- The two anticommutation signs cancel, one on each site. -/
theorem component_commute (e : Edge n) (j k : Fin 3) :
    Commute (e.component j) (e.component k) := by
  have hi : pauliProductIndex j.succ k.succ = pauliProductIndex k.succ j.succ := by
    fin_cases j <;> fin_cases k <;> rfl
  have hs : pauliProductPhase j.succ k.succ * pauliProductPhase j.succ k.succ =
      pauliProductPhase k.succ j.succ * pauliProductPhase k.succ j.succ := by
    fin_cases j <;> fin_cases k <;> norm_num [pauliProductPhase]
  change e.component j * e.component k = e.component k * e.component j
  simp only [Edge.component, ← pair_tensor e.distinct, ← partitionLift_mul,
    ← mul_kronecker_mul, pauli_multiplication, smul_kronecker, kronecker_smul, smul_smul,
    hi, hs]

/-- With an independent pulse per axis the anisotropy changes just the Z
angle. No approximation is used to separate the three factors. -/
theorem factorization (e : Edge n) (Δ t : ℝ) :
    HamiltonianEvolution (e.term Δ) t =
      HamiltonianEvolution (e.component 0) t * HamiltonianEvolution (e.component 1) t *
        HamiltonianEvolution (e.component 2) (Δ * t) := by
  have hx := component_commute e 0 1
  have hz := ((component_commute e 0 2).add_left (component_commute e 1 2)).smul_right
    (Δ : ℂ)
  rw [e.term_eq, ← scaled_evolution]
  unfold HamiltonianEvolution
  rw [smul_add, Matrix.exp_add_of_commute _ _ ((hz.smul_left _).smul_right _), smul_add,
    Matrix.exp_add_of_commute _ _ ((hx.smul_left _).smul_right _)]

/-- Separate Z, Y and X rotations, listed chronologically. -/
def splitPulses (e : Edge n) (Δ t : ℝ) : List (Pulse n) :=
  pulses e 2 2 (Δ * t) ++ pulses e 1 1 t ++ pulses e 0 0 t

/-- The literal list uses six signed phase gates. -/
theorem split_angles (e : Edge n) (Δ t : ℝ) :
    angles (splitPulses e Δ t) = [Δ*t, -(Δ*t), t, -t, t, -t] := rfl

/-- The separate rotation table implements a full XXZ interaction with
six CNOTs. The three-CNOT `Edge.word` has exactly the same action. -/
theorem split_execution (e : Edge n) (Δ t : ℝ) :
    Realizes ((splitPulses e Δ t).map emit) 6 (HamiltonianEvolution (e.term Δ) t) := by
  rw [splitPulses, List.map_append, List.map_append, factorization, mul_assoc]
  exact (((pulses_spec e 2 2 (Δ*t)).2.append (pulses_spec e 1 1 t).2).append
    (pulses_spec e 0 0 t).2)

end Qatlib.Papers.GroundDBrak24.MainResults.PauliFactors
