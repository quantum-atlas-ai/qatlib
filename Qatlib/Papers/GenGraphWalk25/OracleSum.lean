/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Graphs.HyperedgePorts.Boundary
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Composed hyperedge oracles and witness costs

[Cornelissen2025GeneralizedWalk], Theorem 5.7. The glued oracle is the
dependent block diagonal matrix. Local cross-pairing certificates
assemble into the boundary certificate, and squared witness costs add.
-/

@[expose] public section

namespace Qatlib.Papers.GenGraphWalk25.OracleSum

open Qatlib.Concepts.HyperedgePorts.Boundary
open Matrix
open scoped BigOperators

/-- The direct-sum oracle indexed by the hyperedge and its local workspace. -/
noncomputable def composedOracle {E : Type} [DecidableEq E] {W : E → Type}
    (oracles : ∀ e, Matrix (W e) (W e) ℂ) :
    Matrix (Σ e, W e) (Σ e, W e) ℂ :=
  Matrix.blockDiagonal' oracles

/-- The direct sum of local unitaries is unitary. -/
theorem composed_oracle_unitary {E : Type} [Fintype E] [DecidableEq E] {W : E → Type}
    [∀ e, Fintype (W e)] [∀ e, DecidableEq (W e)]
    (oracles : ∀ e, Matrix (W e) (W e) ℂ)
    (unitary : ∀ e, oracles e ∈ Matrix.unitaryGroup (W e) ℂ) :
    composedOracle oracles ∈ Matrix.unitaryGroup (Σ e, W e) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, composedOracle,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have identity : (fun e => (oracles e)ᴴ * oracles e) = (1 : ∀ e, Matrix (W e) (W e) ℂ) := by
    funext e
    simpa only [Matrix.star_eq_conjTranspose, Pi.one_apply] using (Matrix.mem_unitaryGroup_iff'.mp (unitary e))
  rw [identity, Matrix.blockDiagonal'_one]

/-- The matrix representing the cross term `I - O_x† O_y` preserves blocks. -/
theorem composed_gap_eq_block {E : Type} [Fintype E] [DecidableEq E] {W : E → Type}
    [∀ e, Fintype (W e)] [∀ e, DecidableEq (W e)]
    (left right : ∀ e, Matrix (W e) (W e) ℂ) :
    1 - (composedOracle left)ᴴ * composedOracle right =
      composedOracle (fun e => 1 - (left e)ᴴ * right e) := by
  unfold composedOracle
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_sub]
  rfl

/-- The direct-sum operator acts locally on each workspace block. -/
theorem composed_action {E : Type} [Fintype E] [DecidableEq E] {W : E → Type}
    [∀ e, Fintype (W e)] (oracles : ∀ e, Matrix (W e) (W e) ℂ)
    (state : ∀ e, W e → ℂ) (e : E) (i : W e) :
    (composedOracle oracles *ᵥ (fun p : Σ e, W e => state p.1 p.2)) ⟨e, i⟩ =
      (oracles e *ᵥ state e) i := by
  simp only [composedOracle, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single e]
  · simp
  · intro other _ distinct
    simp [Matrix.blockDiagonal'_apply_ne, Ne.symm distinct]
  · simp

/-- The conjugate pairing of the plus witness with the gap acting on the minus witness. -/
noncomputable def crossValue {I : Type} [Fintype I] (gap : Matrix I I ℂ)
    (plus minus : I → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (plus i) * (gap *ᵥ minus) i

/-- The composed cross value is the sum of the component cross values. -/
theorem composed_cross_eq_sum {E : Type} [Fintype E] [DecidableEq E] {W : E → Type}
    [∀ e, Fintype (W e)] (gap : ∀ e, Matrix (W e) (W e) ℂ)
    (plus minus : ∀ e, W e → ℂ) :
    crossValue (composedOracle gap) (fun p => plus p.1 p.2) (fun p => minus p.1 p.2) =
      ∑ e, crossValue (gap e) (plus e) (minus e) := by
  unfold crossValue
  rw [Fintype.sum_sigma]
  simp only [composed_action]

/-- The cross-pairing feasibility condition of the hyperedge composition
theorem follows from the local conditions and vanishing internal flow. -/
theorem hyperedge_cross_feasible {E V D : Type} [Fintype E] [DecidableEq E] [Fintype V]
    {W : E → Type} [∀ e, Fintype (W e)] [∀ e, DecidableEq (W e)]
    (network : PortNetwork E V D)
    (internal : ∀ x v, v ∉ network.boundary → netFlow network x v = 0)
    (oracles : D → ∀ e, Matrix (W e) (W e) ℂ)
    (plus minus : D → ∀ e, W e → ℂ)
    (localFeasible : ∀ e x y, localPair network e x y =
      crossValue (1 - (oracles x e)ᴴ * oracles y e) (plus x e) (minus y e))
    (x y : D) :
    boundaryPair network x y =
      crossValue (1 - (composedOracle (oracles x))ᴴ * composedOracle (oracles y))
        (fun p => plus x p.1 p.2) (fun p => minus y p.1 p.2) := by
  rw [boundary_pair_eq_sum network internal, composed_gap_eq_block, composed_cross_eq_sum]
  exact Finset.sum_congr rfl fun e _ => localFeasible e x y

/-- The squared norm of either sign of the concatenated witness is the
sum of the individual squared norms. -/
theorem glued_witness_cost {E : Type} [Fintype E] {W : E → Type} [∀ e, Fintype (W e)]
    (witness : ∀ e, W e → ℂ) :
    (∑ p : (Σ e, W e), Complex.normSq (witness p.1 p.2)) =
      ∑ e, ∑ i, Complex.normSq (witness e i) := by
  rw [Fintype.sum_sigma]

end Qatlib.Papers.GenGraphWalk25.OracleSum
