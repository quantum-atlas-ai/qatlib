/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical control of the marked part of the adjacency image

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Swap the amplitudes at the two endpoints of every matching edge. -/
def reversed (x : Vec m) : Vec m := WithLp.toLp 2 (fun v => x (Simplex.flip v))

/-- The matching preserves the norm. -/
theorem reversed_norm (x : Vec m) : ‖reversed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (reversal m) (fun v => ‖x v‖^2)

/-- The contribution at a single extra vertex has at most square-root size. -/
theorem single_image (x : Vec m) (v : Vertex m) :
    ‖op (adjacency m) x v‖ ≤ Real.sqrt m*‖x‖ := by
  have ha : (adjacency m).IsHermitian :=
    ((blocks_hermitian m).sub Matrix.isHermitian_one).add (matching_hermitian m)
  have he : ⟪ket v,op (adjacency m) x⟫_ℂ = op (adjacency m) x v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp [ket_at,mul_ite]
  rw [← he,← test_hermitian ha]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [neighbor_norm])

/-- Separate the constant term, diagonal subtraction and matching in
the component on a single row. -/
theorem project_row (i : Label m) (x : Vec m) :
    op (oracle (rows {i})) (op (adjacency m) x) =
      Simplex.row x.ofLp i • indicator (rows {i}) - op (oracle (rows {i})) x +
      op (oracle (rows {i})) (reversed x) := by
  ext1 u
  have h : reversed x u = x (Simplex.flip u) := rfl
  by_cases hu : u.1 = i <;> simp [oracle_at,at_state,ind_at,in_rows,hu,h]

/-- The marked projection of A costs a row sum and smaller terms. -/
theorem projected_image (hv : v.1 ≠ i) (x : Vec m) :
    ‖op (oracle (packed i v)) (op (adjacency m) x)‖ ≤
      Real.sqrt m * ‖Simplex.row x.ofLp i‖ + (Real.sqrt m + 2)*‖x‖ := by
  rw [unpack hv,project_row]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) (contract _ _))) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,ind_norm,rows_card,Finset.card_singleton,one_mul,
    reversed_norm,ket_norm,mul_one]
  linarith [single_image x v,contract (rows {i}) x]

end Qatlib.Papers.WongMultimark16.Search.Physical
