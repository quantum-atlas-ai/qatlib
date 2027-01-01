/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.DoiTrotter
public import Qatlib.Papers.GroundDBrak24.MainResults.SegmentProgram
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RelabelOperatorNorm

/-!
# Trotter errors in register coordinates

The error bounds for Eqs. (49) and (50) in [GroundDBrak24] use `Fin D`
indices. Relabeling by `bitVecEquiv` gives the same estimates directly on
the addressed gate register, including the commutators on the right.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.RegisterTrotter

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open SegmentProgram

variable {n m : ℕ}

private def coordinates : RegOp n ≃ₐ[ℂ] Operator (2 ^ n) :=
  Matrix.reindexAlgEquiv ℂ ℂ (bitVecEquiv n)

private theorem coordinates_norm (A : RegOp n) : ‖coordinates A‖ = ‖A‖ :=
  BornBridge.l2_norm_relabelGate (bitVecEquiv n) A

private theorem coordinates_comm (A B : RegOp n) :
    coordinates (pfComm A B) = pfComm (coordinates A) (coordinates B) := by
  rw [pfComm, pfComm, map_sub, map_mul, map_mul]

private theorem coordinates_evolution (H : RegOp n) (t : ℝ) :
    coordinates (HamiltonianEvolution H t) = HamiltonianEvolution (coordinates H) t := by
  rw [HamiltonianEvolution, HamiltonianEvolution, ← map_smul]
  exact (Qatlib.Papers.ManyBodySim96.MainResults.exp_reindex (bitVecEquiv n) _).symm

/-- Pairwise commutator sum for a product written in increasing matrix order. -/
def commutatorSum (H : Fin m → RegOp n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then ‖pfComm (H i.rev) (H j.rev)‖ else 0

/-- Equation (49) in the operator norm on the bit register itself. -/
theorem lie_error (M : ℕ) (H : Fin m → RegOp n) (t : ℝ)
    (hM : 0 < M) (hH : ∀ j, (H j).IsHermitian) :
    ‖(List.ofFn (fun j => HamiltonianEvolution (H j) (t/M))).prod ^ M -
      HamiltonianEvolution (∑ j, H j) t‖ ≤ t^2 / (2*M) * commutatorSum H := by
  have h := doi_lie_error (2 ^ n) m M (fun j => coordinates (H j)) t hM
    (fun j => (hH j).reindex (bitVecEquiv n))
  rw [← coordinates_norm, map_sub, map_pow, map_list_prod, List.map_ofFn,
    coordinates_evolution, map_sum]
  simp only [Function.comp_def, coordinates_evolution]
  simpa only [pfCommutatorSum, ← coordinates_comm, coordinates_norm, commutatorSum] using h

/-- The nested commutators controlling the symmetric step. -/
def strangConstant (A B : RegOp n) : ℝ :=
  ‖pfComm B (pfComm B A)‖ / 12 + ‖pfComm A (pfComm A B)‖ / 24

/-- Equation (50) in the same basis as the circuit. -/
theorem strang_error (M : ℕ) (A B : RegOp n) (t : ℝ)
    (hM : 0 < M) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖(HamiltonianEvolution A (t/(2*M)) * HamiltonianEvolution B (t/M) *
        HamiltonianEvolution A (t/(2*M))) ^ M - HamiltonianEvolution (A+B) t‖ ≤
      (|t|^3 / (M : ℝ)^2) * strangConstant A B := by
  have h := doi_strang_error (2 ^ n) M (coordinates A) (coordinates B) t hM
    (hA.reindex (bitVecEquiv n)) (hB.reindex (bitVecEquiv n))
  rw [← coordinates_norm, map_sub, map_pow, map_mul, map_mul, coordinates_evolution,
    coordinates_evolution, coordinates_evolution, map_add]
  simpa only [← coordinates_comm, coordinates_norm, strangConstant] using h

end Qatlib.Papers.GroundDBrak24.MainResults.RegisterTrotter
