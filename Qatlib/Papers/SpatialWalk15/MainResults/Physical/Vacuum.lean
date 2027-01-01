/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The vacuum and single-excitation sectors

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

/-- Add a vacuum basis state of energy zero, denoted by none. The
single-excitation sector retains all the original sites. -/
def extension (H : Matrix V V ℂ) : Matrix (Option V) (Option V) ℂ :=
  Matrix.of fun i j => i.elim 0 (fun u => j.elim 0 (fun v => H u v))

/-- Linear embedding into the single-excitation sector. -/
def excitation (V : Type) [Fintype V] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ (Option V) where
  toFun x := WithLp.toLp 2 fun i => i.elim 0 (fun j => x j)
  map_add' x y := by ext1 i; cases i <;> simp
  map_smul' a x := by ext1 i; cases i <;> simp

omit [DecidableEq V] in
/-- The embedded state has no vacuum component. -/
theorem excitation_none (x : EuclideanSpace ℂ V) : excitation V x none = 0 := rfl

omit [DecidableEq V] in
/-- Coordinates on the original sites agree. -/
theorem excitation_some (x : EuclideanSpace ℂ V) (i : V) :
    excitation V x (some i) = x i := rfl

omit [DecidableEq V] in
/-- The single-excitation embedding preserves norm. -/
theorem excitation_norm (x : EuclideanSpace ℂ V) : ‖excitation V x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_option]
  simp [excitation_none,excitation_some]

omit [Fintype V] [DecidableEq V] in
/-- The vacuum block does not spoil Hermiticity. -/
theorem extension_hermitian (h : H.IsHermitian) : (extension H).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [extension]
  exact h.apply _ _

/-- The added sector is unaffected by the generator. -/
theorem vacuum_zero (H : Matrix V V ℂ) :
    op (extension H) (ket none) = 0 := by
  ext1 i
  rw [apply_column]
  cases i <;> simp [extension]

/-- The generator on the single-excitation sector is the given one. -/
theorem excitation_action (H : Matrix V V ℂ) (x : EuclideanSpace ℂ V) :
    op (extension H) (excitation V x) = excitation V (op H x) := by
  ext1 i
  rw [at_vertex,mulVec,dotProduct,Fintype.sum_option]
  cases i with
  | none => simp [extension,excitation_none]
  | some i =>
    rw [excitation_some,at_vertex,mulVec,dotProduct]
    simp [extension,excitation_some]

/-- A single-site pulse embeds as the respective computational basis vector. -/
theorem excitation_ket (i : V) : excitation V (ket i) = ket (some i) := by
  ext1 j
  cases j <;> simp [excitation_none,excitation_some,ket_at]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
