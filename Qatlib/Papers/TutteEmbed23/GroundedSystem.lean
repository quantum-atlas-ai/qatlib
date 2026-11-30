/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Grounded Tutte equations and coordinate readout

[FukuzawaGoodrichIrani2023], §§1 and 3.1, fix the vertices on the outer face
and use the interior block of the graph Laplacian to solve each coordinate.
A nonempty pinned boundary in a connected graph removes the Laplacian
kernel. A separate error estimate converts a normalized real solution
and a supplied scale estimate into a coordinate interval.

[Paper](https://arxiv.org/pdf/2307.08851v2)
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.TutteEmbed23

variable {Interior Boundary : Type*}
variable [Fintype Interior] [Fintype Boundary] [DecidableEq Interior] [DecidableEq Boundary]

/-- Restrict the full combinatorial Laplacian to interior rows and columns. -/
def groundedMatrix (G : SimpleGraph (Interior ⊕ Boundary)) [DecidableRel G.Adj] :
    Matrix Interior Interior ℝ :=
  (G.lapMatrix ℝ).submatrix Sum.inl Sum.inl

/-- The known boundary coordinates moved to the right-hand side of the interior equations. -/
def boundaryRhs (G : SimpleGraph (Interior ⊕ Boundary)) [DecidableRel G.Adj]
    (fixed : Boundary → ℝ) (i : Interior) : ℝ :=
  -(∑ b, G.lapMatrix ℝ (.inl i) (.inr b) * fixed b)

/-- Only pinned neighbors contribute to the right-hand side of an interior row. -/
theorem boundary_rhs_eq_neighbor_sum (G : SimpleGraph (Interior ⊕ Boundary)) [DecidableRel G.Adj]
    (fixed : Boundary → ℝ) (i : Interior) :
    boundaryRhs G fixed i = ∑ b, if G.Adj (.inl i) (.inr b) then fixed b else 0 := by
  rw [boundaryRhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, Sum.inl_ne_inr, ite_false, SimpleGraph.adjMatrix_apply, zero_sub,
    neg_mul, neg_neg, ite_mul, one_mul, zero_mul]

/-- The interior Laplacian residual splits into the unknown interior block and the fixed boundary. -/
theorem interior_residual (G : SimpleGraph (Interior ⊕ Boundary)) [DecidableRel G.Adj]
    (x : Interior → ℝ) (fixed : Boundary → ℝ) (i : Interior) :
    (G.lapMatrix ℝ *ᵥ Sum.elim x fixed) (.inl i) =
      (groundedMatrix G *ᵥ x) i - boundaryRhs G fixed i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, groundedMatrix,
    Matrix.submatrix_apply, Sum.elim_inl, Sum.elim_inr, boundaryRhs, sub_neg_eq_add]

/-- The grounded system imposes harmonicity exactly at the interior vertices. -/
theorem grounded_system_iff (G : SimpleGraph (Interior ⊕ Boundary)) [DecidableRel G.Adj]
    (x : Interior → ℝ) (fixed : Boundary → ℝ) :
    groundedMatrix G *ᵥ x = boundaryRhs G fixed ↔
      ∀ i, (G.lapMatrix ℝ *ᵥ Sum.elim x fixed) (.inl i) = 0 := by
  constructor
  · intro h i
    rw [interior_residual, h, sub_self]
  · intro h
    funext i
    exact sub_eq_zero.mp ((interior_residual G x fixed i).symm.trans (h i))

/-- On a connected graph, pinning at least one vertex makes the grounded kernel trivial. -/
theorem grounded_kernel_eq_zero [Nonempty Boundary] (G : SimpleGraph (Interior ⊕ Boundary))
    [DecidableRel G.Adj] (hG : G.Connected) (x : Interior → ℝ)
    (hx : groundedMatrix G *ᵥ x = 0) : x = 0 := by
  have hb : boundaryRhs G (0 : Boundary → ℝ) = 0 := by
    funext i
    simp [boundaryRhs]
  let z := Sum.elim x (0 : Boundary → ℝ)
  have hleft : ∀ i : Interior, (G.lapMatrix ℝ *ᵥ z) (.inl i) = 0 :=
    (grounded_system_iff G x 0).mp (hx.trans hb.symm)
  have henergy : (G.lapMatrix ℝ).toLinearMap₂' ℝ z z = 0 := by
    rw [Matrix.toLinearMap₂'_apply', dotProduct, Fintype.sum_sum_type]
    have hsumInterior : (∑ i : Interior, z (.inl i) *
        (G.lapMatrix ℝ *ᵥ z) (.inl i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hleft i, mul_zero]
    have hsumBoundary : (∑ b : Boundary, z (.inr b) *
        (G.lapMatrix ℝ *ᵥ z) (.inr b)) = 0 := by
      simp [z]
    rw [hsumInterior, hsumBoundary, add_zero]
  have hconst := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ z).mp henergy
  obtain ⟨b⟩ := ‹Nonempty Boundary›
  funext i
  exact hconst (.inl i) (.inr b) (hG.preconnected _ _)

omit [Fintype Interior] [Fintype Boundary] [DecidableEq Interior] [DecidableEq Boundary] in
/-- Boundary data remain exactly pinned when interior coordinates are joined to them. -/
theorem stitched_boundary (x : Interior → ℝ) (fixed : Boundary → ℝ) (b : Boundary) :
    Sum.elim x fixed (.inr b) = fixed b := rfl

omit [Fintype Boundary] [DecidableEq Interior] [DecidableEq Boundary] in
/-- Componentwise reconstruction after a normalized solve with a separate scale estimate.
Both amplitude error and scale error are supplied; sampling in the computational basis
alone only supplies squared magnitudes. -/
theorem coordinate_readout_error (x normalized reported : Interior → ℝ)
    (scale reportedScale ε δ : ℝ) (hε : 0 ≤ ε)
    (hx : ∀ i, x i = scale * normalized i)
    (hstate : (∑ i, (reported i - normalized i) ^ 2) ≤ ε ^ 2)
    (hscale : |reportedScale - scale| ≤ δ) (i : Interior) :
    |reportedScale * reported i - x i| ≤
      |reportedScale| * ε + δ * |normalized i| := by
  have hsingle : (reported i - normalized i) ^ 2 ≤ ε ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (reported j - normalized j))
      (Finset.mem_univ i)).trans hstate
  have hpoint : |reported i - normalized i| ≤ ε :=
    (sq_le_sq₀ (abs_nonneg _) hε).mp (by simpa only [sq_abs] using hsingle)
  calc
    |reportedScale * reported i - x i| =
        |reportedScale * (reported i - normalized i) +
          (reportedScale - scale) * normalized i| := by rw [hx i]; congr 1; ring
    _ ≤ |reportedScale * (reported i - normalized i)| +
        |(reportedScale - scale) * normalized i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hpoint (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hscale (abs_nonneg _))

end Qatlib.Papers.TutteEmbed23
