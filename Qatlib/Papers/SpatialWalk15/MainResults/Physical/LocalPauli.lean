/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Readout
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-qubit operations on the receiver register

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

open scoped Kronecker
open QubitPauli

/-- A local gate on Alice, with identity on Bob and the environment. -/
def alice (V : Type) [DecidableEq V] (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  U ⊗ₖ (1 : Matrix (Fin 2 × Option V) (Fin 2 × Option V) ℂ)

/-- Any one-qubit unitary gives a unitary on the whole register. -/
theorem alice_unitary (V : Type) [Fintype V] [DecidableEq V] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (h : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    alice V U ∈ Matrix.unitaryGroup (Receivers V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,alice,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,mul_one]
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose] at h
  rw [h,Matrix.one_kronecker_one]

/-- Invariance of the amplitude under a common unitary. -/
theorem unitary_pair (h : H ∈ Matrix.unitaryGroup V ℂ) (x y : EuclideanSpace ℂ V) :
    ⟪op H x,op H y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have he : op (star H) (op H y) = y := by
    change (op (star H) * op H) y = y
    rw [← map_mul,Matrix.mem_unitaryGroup_iff'.mp h,map_one]
    rfl
  calc
    _ = ⟪x,op (star H) (op H y)⟫_ℂ := by
      rw [map_star]
      exact (ContinuousLinearMap.adjoint_inner_right (op H) _ _).symm
    _ = _ := by rw [he]

/-- Products of local operations act on the same single qubit. -/
theorem alice_mul (V : Type) [DecidableEq V] (U W : Matrix (Fin 2) (Fin 2) ℂ)
    [Fintype V] : alice V (U*W) = alice V U * alice V W := by
  rw [alice,alice,alice,← Matrix.mul_kronecker_mul,mul_one]

/-- Local X switches Alice's occupation, leaving the spectator label fixed. -/
theorem alice_x (a : Fin 2) (r : Fin 2 × Option V) :
    op (alice V pauliX) (ket (a,r)) = ket (1-a,r) := by
  ext1 i
  obtain ⟨k,s⟩ := i
  rw [apply_column,alice,kroneckerMap_apply,Matrix.one_apply,ket_at]
  fin_cases k <;> fin_cases a <;> simp [pauliX]

/-- Local Z changes only the sign of the occupied Alice component. -/
theorem alice_z (a : Fin 2) (r : Fin 2 × Option V) :
    op (alice V pauliZ) (ket (a,r)) = (if a = 0 then (1:ℂ) else -1) • ket (a,r) := by
  ext1 i
  obtain ⟨k,s⟩ := i
  rw [apply_column,alice,kroneckerMap_apply,Matrix.one_apply,PiLp.smul_apply,ket_at]
  fin_cases k <;> fin_cases a <;> simp [pauliZ]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
