/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MethodOfLines26.ParabolicBase.Source.Model
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Diagonal similarity and Gram factors for nonperiodic stencils

[LiangLiu2026], Lemmas 19–20
([arXiv:2606.03407v1](https://arxiv.org/abs/2606.03407v1)), use a geometric diagonal
similarity to symmetrize centered convection–diffusion differences. The two off-diagonal
coefficients become the same negative square root. The Dirichlet factor includes both
exterior edges, while the Neumann factor has a zero column and no exterior edges.
The Neumann endpoint formulas use grids with at least two nodes.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.MethodOfLines26.ParabolicBase.Source

namespace Qatlib.Papers.MethodOfLines26.ParabolicBase

/-- A real tridiagonal stencil with diagonal `d` and constant adjacent entries `-r`. -/
def symmetricStencil {N : ℕ} (d : Fin N → ℝ) (r : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then d i else if j.val = i.val + 1 ∨ i.val = j.val + 1 then -r else 0

/-- The Neumann stencil diagonal on a grid with distinct endpoints. -/
def neumannDiagonal {N : ℕ} (α : ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 then 1 + α else if i.val = N - 1 then 1 - α else 2

/-- The geometric diagonal weight is the ratio of the two positive edge weights. -/
private theorem theta_eq_ratio {α : ℝ} (hl : -1 < α) :
    theta α = Real.sqrt (1 + α) / Real.sqrt (1 - α) := by
  rw [theta, Real.sqrt_div (by linarith : 0 ≤ 1 + α)]

/-- Conjugating a tridiagonal convection–diffusion stencil leaves its diagonal
unchanged and replaces both adjacent entries by the negative geometric mean. -/
private theorem similarity {N : ℕ} (d : Fin N → ℝ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    simP N α * (of fun i j =>
      if i = j then d i else if j.val = i.val + 1 then -(1 + α)
      else if i.val = j.val + 1 then -(1 - α) else 0) * simPInv N α =
      symmetricStencil d (Real.sqrt (1 - α ^ 2)) := by
  have ha : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < theta α := by rw [theta_eq_ratio hl]; exact div_pos ha hb
  have hprod : Real.sqrt (1 - α ^ 2) = Real.sqrt (1 + α) * Real.sqrt (1 - α) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + α)]
    congr 1
    ring
  have hupper : (1 + α) = theta α * Real.sqrt (1 - α ^ 2) := by
    rw [theta_eq_ratio hl, hprod]
    field_simp [hb.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + α by linarith)]
  have hlower : theta α * (1 - α) = Real.sqrt (1 - α ^ 2) := by
    rw [theta_eq_ratio hl, hprod]
    field_simp [hb.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - α by linarith)]
  ext i j
  simp only [simP, simPInv, mul_diagonal, diagonal_mul, of_apply, symmetricStencil]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    field_simp [ht.ne']
  · by_cases hnext : j.val = i.val + 1
    · simp only [ite_eq_right hij, ite_eq_left hnext,
        ite_eq_left (Or.inl hnext : j.val = i.val + 1 ∨ i.val = j.val + 1)]
      rw [hnext, pow_succ, hupper]
      field_simp [ht.ne']
    · by_cases hprev : i.val = j.val + 1
      · simp only [ite_eq_right hij, ite_eq_right hnext, ite_eq_left hprev,
          ite_eq_left (Or.inr hprev : j.val = i.val + 1 ∨ i.val = j.val + 1)]
        rw [hprev, pow_succ]
        calc
          _ = -(theta α * (1 - α)) := by field_simp [ht.ne']
          _ = _ := by rw [hlower]
      · simp [hij, hnext, hprev]

/-- The Dirichlet stencil is diagonally similar to the symmetric tridiagonal
matrix with diagonal two and adjacent entries `-√(1 - α²)`. -/
theorem dirichlet_diagonal_similarity (N : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    simP N α * tridiagInterior N α * simPInv N α =
      symmetricStencil (fun _ => 2) (Real.sqrt (1 - α ^ 2)) :=
  similarity _ hl hu

/-- The Neumann stencil is diagonally similar to the symmetric tridiagonal
matrix with endpoint diagonals `1 + α` and `1 - α` and adjacent entries `-√(1 - α²)`. -/
theorem neumann_diagonal_similarity (n : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    simP (n + 2) α * tridiagBoundary (n + 2) α * simPInv (n + 2) α =
      symmetricStencil (neumannDiagonal α) (Real.sqrt (1 - α ^ 2)) :=
  similarity _ hl hu

/-- Each Dirichlet row has its two edge weights at the two successive column indices. -/
private theorem dirichlet_row {N : ℕ} (α : ℝ) (i : Fin N) :
    DInterior N α i = Pi.single i.castSucc (Real.sqrt (1 + α)) +
      Pi.single i.succ (-Real.sqrt (1 - α)) := by
  ext k
  simp only [DInterior, Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | ring

/-- The rectangular Dirichlet edge factor in Lemma 19 gives the symmetric
stencil as a Gram product. This includes the single-interior-node grid. -/
theorem dirichlet_gram (N : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    symmetricStencil (N := N) (fun _ => 2) (Real.sqrt (1 - α ^ 2)) =
      DInterior N α * (DInterior N α)ᵀ := by
  have hprod : Real.sqrt (1 - α ^ 2) = Real.sqrt (1 + α) * Real.sqrt (1 - α) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + α)]
    congr 1
    ring
  ext i j
  rw [mul_apply']
  change _ = DInterior N α i ⬝ᵥ DInterior N α j
  rw [dirichlet_row, dirichlet_row, add_dotProduct, single_dotProduct, single_dotProduct]
  simp only [symmetricStencil, Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ, hprod]
  have ha := Real.sq_sqrt (show 0 ≤ 1 + α by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - α by linarith)
  split_ifs <;> first | omega | nlinarith

/-- The Neumann edge factor has a diagonal weight except in the last row
and a preceding edge weight except in the first row. -/
private theorem neumann_row {N : ℕ} (α : ℝ) (i : Fin N) :
    DBoundary N α i =
      Pi.single i (if i.val = N - 1 then 0 else Real.sqrt (1 + α)) +
      Pi.single (⟨i.val - 1, by omega⟩ : Fin N)
        (if i.val = 0 then 0 else -Real.sqrt (1 - α)) := by
  ext k
  simp only [DBoundary, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- The Neumann factor printed in Lemma 20 gives the symmetric stencil as a
Gram product, including its two different endpoint diagonal entries. -/
theorem neumann_gram (n : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    symmetricStencil (neumannDiagonal (N := n + 2) α) (Real.sqrt (1 - α ^ 2)) =
      DBoundary (n + 2) α * (DBoundary (n + 2) α)ᵀ := by
  have ha := Real.sq_sqrt (show 0 ≤ 1 + α by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - α by linarith)
  have hprod : Real.sqrt (1 - α ^ 2) = Real.sqrt (1 + α) * Real.sqrt (1 - α) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + α)]
    congr 1
    ring
  ext i j
  rw [mul_apply']
  change _ = DBoundary (n + 2) α i ⬝ᵥ DBoundary (n + 2) α j
  rw [neumann_row, neumann_row, add_dotProduct, single_dotProduct, single_dotProduct]
  simp only [symmetricStencil, neumannDiagonal, Pi.add_apply, Pi.single_apply, Fin.ext_iff, hprod]
  split_ifs <;> first | omega | nlinarith

/-- In the Euclidean operator norm the Neumann edge factor is bounded by the
sum of the two edge weights, uniformly over grid size. -/
private theorem neumann_factor_norm_le (n : ℕ) (α : ℝ) :
    ‖DBoundary (n + 2) α‖ ≤ Real.sqrt (1 + α) + Real.sqrt (1 - α) := by
  let a : Fin (n + 2) → ℝ := fun i =>
    if i.val = n + 2 - 1 then 0 else Real.sqrt (1 + α)
  let b : Fin (n + 2) → ℝ := fun i =>
    if i.val = 0 then 0 else -Real.sqrt (1 - α)
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.addRight (-(1 : Fin (n + 2)))
  have hD : DBoundary (n + 2) α = diagonal a + diagonal b * σ.permMatrix ℝ := by
    ext i j
    have hp (hi : i.val ≠ 0) : σ i = j ↔ i.val = j.val + 1 := by
      change i + -1 = j ↔ _
      rw [← sub_eq_add_neg, Fin.ext_iff, Fin.val_sub_one_of_ne_zero
        (show i ≠ 0 by intro h; subst i; exact hi rfl)]
      omega
    simp only [DBoundary, Matrix.add_apply, diagonal_mul, diagonal_apply, a, b,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, zero_mul, add_zero]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | ring
    · rw [ite_eq_right hi]
      simp only [hp hi]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | ring
  have ha : ‖diagonal a‖ ≤ Real.sqrt (1 + α) := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    dsimp [a]
    split_ifs
    · simpa only [abs_zero] using Real.sqrt_nonneg (1 + α)
    · exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).le
  have hb : ‖diagonal b‖ ≤ Real.sqrt (1 - α) := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    dsimp [b]
    split_ifs
    · simpa only [abs_zero] using Real.sqrt_nonneg (1 - α)
    · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hD]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  exact (l2_opNorm_mul _ _).trans (by
    simpa only [mul_one] using mul_le_mul hb (permMatrix_l2_opNorm_le (𝕜 := ℝ) σ)
      (norm_nonneg _) (Real.sqrt_nonneg _))

/-- The normalized Neumann convection–diffusion stencil becomes positive
semidefinite under similarity and has Euclidean operator norm at most four. -/
theorem neumann_stencil_spectral_bounds (n : ℕ) {α : ℝ} (hl : -1 < α) (hu : α < 1) :
    let A := simP (n + 2) α * tridiagBoundary (n + 2) α * simPInv (n + 2) α
    A.PosSemidef ∧ ‖A‖ ≤ 4 := by
  dsimp only
  rw [neumann_diagonal_similarity n hl hu, neumann_gram n hl hu,
    ← conjTranspose_eq_transpose_of_trivial]
  refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
  have ha := Real.sq_sqrt (show 0 ≤ 1 + α by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - α by linarith)
  have hsum : Real.sqrt (1 + α) + Real.sqrt (1 - α) ≤ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 + α) - Real.sqrt (1 - α)),
      sq_nonneg (Real.sqrt (1 + α) + Real.sqrt (1 - α) - 2)]
  calc
    _ ≤ ‖DBoundary (n + 2) α‖ * ‖(DBoundary (n + 2) α)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ 4 := by
      rw [l2_opNorm_conjTranspose]
      have h := (neumann_factor_norm_le n α).trans hsum
      calc
        _ ≤ (2 : ℝ) * 2 := mul_le_mul h h (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num

end Qatlib.Papers.MethodOfLines26.ParabolicBase
