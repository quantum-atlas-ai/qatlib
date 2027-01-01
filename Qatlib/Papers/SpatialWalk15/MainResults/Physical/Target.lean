/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rank-one target and the physical Hamiltonian

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- The projector onto a normalized target, represented in the vertex basis. -/
def target (w : EuclideanSpace ℂ V) : Matrix V V ℂ :=
  Matrix.of fun i j => w i * star (w j)

omit [Fintype V] [DecidableEq V] in
/-- Hermiticity holds before normalization. -/
theorem target_hermitian (w : EuclideanSpace ℂ V) : (target w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [target,mul_comm]

/-- The action is the scalar overlap times the target vector. -/
theorem apply_target (w x : EuclideanSpace ℂ V) : op (target w) x = ⟪w,x⟫_ℂ • w := by
  ext1 i
  rw [at_vertex,EuclideanSpace.inner_eq_star_dotProduct,PiLp.smul_apply,smul_eq_mul]
  simp only [mulVec,dotProduct,target,Matrix.of_apply,Pi.star_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

omit [Fintype V] in
/-- A computational-basis target gives the paper's site energy. -/
theorem target_ket (i : V) : target (ket i) = mark i := by
  ext j k
  by_cases h : j = k
  · subst k
    by_cases hj : j = i <;> simp [target,ket_at,hj,mark]
  by_cases hj : j = i
  · subst j
    simp [target,ket_at,mark,h,Ne.symm h]
  simp [target,ket_at,mark,h,hj]

omit [DecidableEq V] in
/-- Inner product of a normalized vector with itself. -/
theorem unit_inner (hs : ‖s‖ = 1) : ⟪s,s⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hs]
  norm_num

omit [DecidableEq V] in
/-- Moving a real scalar outside the norm of a ket. -/
theorem scale_norm (a : ℝ) (x : EuclideanSpace ℂ V) :
    ‖(a:ℂ) • x‖ = |a| * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]

/-- The positive sign in Lemma 1. The search convention of (1) takes
the negative of this matrix. -/
def plusOracle (H : Matrix V V ℂ) (a : ℝ) (w : EuclideanSpace ℂ V) :=
  (a:ℂ) • H + target w

omit [Fintype V] [DecidableEq V] in
/-- Both energies in the sum are real. -/
theorem oracle_hermitian (h : H.IsHermitian) (a : ℝ) (w : EuclideanSpace ℂ V) :
    (plusOracle H a w).IsHermitian :=
  (h.smul (show IsSelfAdjoint (a:ℂ) from Complex.conj_ofReal a)).add (target_hermitian w)

/-- Splitting the physical evolution generator into the free and oracle terms. -/
theorem apply_plus (H : Matrix V V ℂ) (a : ℝ) (w x : EuclideanSpace ℂ V) :
    op (plusOracle H a w) x = (a:ℂ) • op H x + ⟪w,x⟫_ℂ • w := by
  rw [plusOracle,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,apply_target]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
