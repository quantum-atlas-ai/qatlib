/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DeletedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing the principal component as in equation 50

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

variable {q r₁ : ℝ}

/-- The scaled residual adjacency in the principal-eigenvector
decomposition. Here a is the scaled principal value. -/
def cutTop (H : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (a : ℝ) :=
  H - (a:ℂ) • target v

/-- Equation 5 when the primed adjacency is read as in equation 50. -/
def primedWalk (H : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (a : ℝ) (i j : V) :=
  -(cutTop H v a + (ends i j + target (outside {i,j})))

omit [Fintype V] [DecidableEq V] in
/-- Hermiticity is preserved by the real rank-one subtraction. -/
theorem cut_hermitian (hh : H.IsHermitian) (v : EuclideanSpace ℂ V) (a : ℝ) :
    (cutTop H v a).IsHermitian :=
  hh.sub ((target_hermitian v).smul
    (show IsSelfAdjoint (a:ℂ) from Complex.conj_ofReal _))

/-- Hermiticity of the modified transfer matrix. -/
theorem primed_hermitian (hh : H.IsHermitian) (v : EuclideanSpace ℂ V) (a : ℝ) (i j : V) :
    (primedWalk H v a i j).IsHermitian :=
  ((cut_hermitian hh _ _).add ((ends_hermitian i j).add (target_hermitian _))).neg

/-- Action of the residual adjacency. -/
theorem cut_apply (H : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (a : ℝ)
    (x : EuclideanSpace ℂ V) :
    op (cutTop H v a) x = op H x - (a:ℂ) • (⟪v,x⟫_ℂ • v) := by
  rw [cutTop,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,apply_target]

/-- Removal kills the principal direction exactly. -/
theorem Principal.cut_zero (h : Principal H v a) : op (cutTop H v a) v = 0 := by
  rw [cut_apply,h.2.2.1,unit_inner h.2.1,one_smul,sub_self]

/-- Operator bound for the whole residual, including arbitrary vectors
not orthogonal to the principal direction. -/
theorem Aligned.cut (h : Aligned H s v a q b) (x : EuclideanSpace ℂ V) :
    ‖op (cutTop H v a) x‖ ≤ 10*b*‖x‖ := by
  let y := x - ⟪v,x⟫_ℂ • v
  have hv := h.2.1.2.1
  have hz : ⟪v,y⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right,inner_smul_right,unit_inner hv,mul_one,sub_self]
  have he : op (cutTop H v a) x = op H y := by
    rw [cut_apply,show y = x - ⟪v,x⟫_ℂ • v from rfl,map_sub,map_smul,h.2.1.2.2.1,smul_comm]
  have hn : ‖y‖ ≤ 2*‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,hv,mul_one]
    have hh := norm_inner_le_norm (𝕜 := ℂ) v x
    rw [hv,one_mul] at hh
    linarith
  rw [he]
  have hb := h.levels.1
  exact (h.off hz).trans ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 5*b)).trans_eq
    (by ring))

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
