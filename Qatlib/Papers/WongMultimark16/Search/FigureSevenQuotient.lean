/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.FigureSevenGraph
public import Qatlib.Papers.WongMultimark16.Search.TwoClassTransfer
import Qatlib.Papers.QHamDescent23.MainResults.Subspace
import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

/-!
# Exact vertex-space reduction for Figure 7a

The two normalized color indicators give an isometric invariant embedding
for [WongMultimark2016], Appendix B.3. The actual uniform state, Hamiltonian
evolution, and marked Born measurement are transported through this embedding.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator
open Finset Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.WongMultimark16.FigureSevenGraph

/-- The square root of the number of vertices of a given color in a clique. -/
def colorRoot (M : ℕ) (j : Fin 2) : ℝ := Real.sqrt (cliqueColorSize M j)

/-- The square root of the number of vertices of a color in all cliques. -/
def colorDenominator (M : ℕ) (j : Fin 2) : ℝ :=
  Real.sqrt ((M : ℝ) + 1) * colorRoot M j

/-- The two columns are the normalized uniform states on the red and blue sets. -/
def colorBasis {M : ℕ} (marks : Marking M) : Matrix (Vertex M) (Fin 2) ℂ :=
  fun x j => if color marks x = j then ((colorDenominator M j)⁻¹ : ℝ) else 0

/-- Embedding a reduced state assigns its normalized color coordinate at each vertex. -/
theorem color_basis_mulVec_apply {M : ℕ} (marks : Marking M) (u : Fin 2 → ℂ)
    (x : Vertex M) :
    (colorBasis marks *ᵥ u) x =
      ((colorDenominator M (color marks x))⁻¹ : ℝ) * u (color marks x) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (color marks x)]
  · simp [colorBasis]
  · intro j _ hj
    simp [colorBasis, Ne.symm hj]
  · simp

/-- Each color has a nonempty fiber when the clique contains more than two vertices. -/
private theorem color_root_pos {M : ℕ} (hM : 2 < M) (j : Fin 2) :
    0 < colorRoot M j := by
  apply Real.sqrt_pos.2
  apply Nat.cast_pos.2
  unfold cliqueColorSize
  split_ifs <;> omega

/-- The square root converts the per-clique cardinality to the normalization factor. -/
private theorem color_root_sq (M : ℕ) (j : Fin 2) :
    colorRoot M j ^ 2 = (cliqueColorSize M j : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

/-- The square of the denominator is the cardinality of the full color class. -/
private theorem color_denominator_sq {M : ℕ} (marks : Marking M) (j : Fin 2) :
    colorDenominator M j ^ 2 = ((colorEvent marks j).card : ℝ) := by
  rw [colorDenominator, mul_pow, Real.sq_sqrt (by positivity), color_root_sq,
    color_event_card, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- The class normalizations have strictly positive denominators. -/
private theorem color_denominator_pos {M : ℕ} (hM : 2 < M) (j : Fin 2) :
    0 < colorDenominator M j :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (color_root_pos hM j)

/-- Each color basis column has total probability one on its support. -/
private theorem color_event_weight {M : ℕ} (hM : 2 < M) (marks : Marking M) (j : Fin 2) :
    ((colorEvent marks j).card : ℝ) * ((colorDenominator M j)⁻¹) ^ 2 = 1 := by
  rw [← color_denominator_sq marks j, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (color_denominator_pos hM j).ne')

/-- The normalized color indicators are orthonormal in the actual vertex space. -/
theorem color_basis_isometry {M : ℕ} (hM : 2 < M) (marks : Marking M) :
    (colorBasis marks)ᴴ * colorBasis marks = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    have hterm (x : Vertex M) :
        (colorBasis marks)ᴴ i x * colorBasis marks x i =
          if color marks x = i then (((colorDenominator M i)⁻¹ : ℝ) : ℂ) ^ 2 else 0 := by
      by_cases hx : color marks x = i
      · simp [Matrix.conjTranspose_apply, colorBasis, hx, pow_two]
      · simp [Matrix.conjTranspose_apply, colorBasis, hx]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((colorEvent marks i).card : ℂ) * (((colorDenominator M i)⁻¹ : ℝ) : ℂ) ^ 2 = 1
    exact_mod_cast color_event_weight hM marks i
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : color marks x = i
    · have hy : color marks x ≠ j := fun hxy => h (hx.symm.trans hxy)
      simp [Matrix.conjTranspose_apply, colorBasis, hy]
    · simp [Matrix.conjTranspose_apply, colorBasis, hx]

/-- Measuring a whole color class after embedding reads precisely its reduced Born weight. -/
theorem measure_color_basis {M : ℕ} (hM : 2 < M) (marks : Marking M) (u : Fin 2 → ℂ)
    (j : Fin 2) : MeasureProb (colorBasis marks *ᵥ u) (colorEvent marks j) = ‖u j‖ ^ 2 := by
  unfold MeasureProb
  calc
    _ = ∑ _x ∈ colorEvent marks j, ((colorDenominator M j)⁻¹) ^ 2 * ‖u j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : color marks x = j := (Finset.mem_filter.mp hx).2
      rw [BornProb, color_basis_mulVec_apply, hx', norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, color_event_weight hM marks j,
        one_mul]

/-- The source initial state has exactly the same amplitude at every vertex. -/
def uniformVertexState (M : ℕ) : Vertex M → ℂ :=
  fun _ => (((Real.sqrt ((M : ℝ) + 1) * Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)

/-- The physical uniform initial state has the original two reduced coordinates. -/
theorem color_basis_initial {M : ℕ} (hM : 2 < M) (marks : Marking M) :
    colorBasis marks *ᵥ twoClassStart (2 / (M : ℝ)) = uniformVertexState M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hstart (j : Fin 2) :
      twoClassStart (2 / (M : ℝ)) j = (Real.sqrt ((cliqueColorSize M j : ℝ) / M) : ℂ) := by
    fin_cases j
    · simp [twoClassStart, cliqueColorSize]
    · change (Real.sqrt (1 - 2 / (M : ℝ)) : ℂ) =
        (Real.sqrt ((cliqueColorSize M 1 : ℝ) / M) : ℂ)
      rw [cliqueColorSize, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        Nat.cast_sub (show 2 ≤ M by omega), Nat.cast_ofNat]
      congr 2
      field_simp
  funext x
  rw [color_basis_mulVec_apply, hstart, Real.sqrt_div (Nat.cast_nonneg _), ← Complex.ofReal_mul]
  have hc : colorRoot M (color marks x) ≠ 0 := (color_root_pos hM _).ne'
  have hr : Real.sqrt ((M : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hm' : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  change (((colorDenominator M (color marks x))⁻¹ *
      (colorRoot M (color marks x) / Real.sqrt (M : ℝ)) : ℝ) : ℂ) =
    uniformVertexState M x
  have heq : (colorDenominator M (color marks x))⁻¹ *
      (colorRoot M (color marks x) / Real.sqrt (M : ℝ)) =
      (Real.sqrt ((M : ℝ) + 1) * Real.sqrt (M : ℝ))⁻¹ := by
    dsimp only [colorDenominator]
    field_simp [hc, hr, hm']
  exact congrArg Complex.ofReal heq

/-- The reduced adjacency matrix has the products of the square roots of the per-clique counts. -/
def colorAdjacency (M : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (colorRoot M i : ℂ) * (colorRoot M j : ℂ)

/-- The real color coefficient identity arising from the row sum over one clique. -/
private theorem clique_sum_coefficient {M : ℕ} (hM : 2 < M) (i j : Fin 2) :
    (cliqueColorSize M j : ℝ) * (colorDenominator M j)⁻¹ =
      (colorDenominator M i)⁻¹ * (colorRoot M i * colorRoot M j) := by
  have hi := (color_root_pos hM i).ne'
  have hj := (color_root_pos hM j).ne'
  have h := (Real.sqrt_pos.2 (by positivity : 0 < (M : ℝ) + 1)).ne'
  rw [← color_root_sq]
  unfold colorDenominator
  field_simp [hi, hj, h]

/-- Adjacency on color-constant vectors reduces to the exact two-by-two color adjacency. -/
theorem adjacency_color_basis {M : ℕ} (hM : 2 < M) (marks : Marking M) :
    adjacency M * colorBasis marks = colorBasis marks * colorAdjacency M := by
  ext x j
  have hleft : (adjacency M * colorBasis marks) x j =
      (cliqueColorSize M j : ℂ) * (((colorDenominator M j)⁻¹ : ℝ) : ℂ) := by
    change (adjacency M *ᵥ (fun y => colorBasis marks y j)) x = _
    rw [adjacency_mulVec]
    have hbridge : colorBasis marks (bridge x) j = colorBasis marks x j := by
      simp [colorBasis]
    rw [hbridge, sub_add_cancel]
    simp only [colorBasis, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, clique_color_card]
  rw [hleft, Matrix.mul_apply, Finset.sum_eq_single (color marks x)]
  · simp [colorBasis, colorAdjacency]
    exact_mod_cast clique_sum_coefficient hM (color marks x) j
  · intro i _ hi
    simp [colorBasis, Ne.symm hi]
  · simp

/-- The exact two-color Hamiltonian for an arbitrary search rate. -/
def colorHamiltonian (M : ℕ) (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(γ : ℂ)) • colorAdjacency M - diagonal (fun j => if j = 0 then 1 else 0)

/-- The search Hamiltonian on the full graph preserves the two columns and acts as
the two-color Hamiltonian on their span. -/
theorem hamiltonian_color_basis {M : ℕ} (hM : 2 < M) (marks : Marking M) (γ : ℝ) :
    hamiltonian marks γ * colorBasis marks = colorBasis marks * colorHamiltonian M γ := by
  have hproj :
      Matrix.diagonal (fun x => if marks.red x then (1 : ℂ) else 0) * colorBasis marks =
        colorBasis marks * Matrix.diagonal (fun j : Fin 2 => if j = 0 then (1 : ℂ) else 0) := by
    ext x j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases j <;> cases h : marks.red x <;> simp [colorBasis, color, h]
  simp only [hamiltonian, colorHamiltonian, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, adjacency_color_basis hM marks, hproj]

/-- At the source rate, the exact graph quotient is the previously proved finite-size model. -/
theorem resonant_color_hamiltonian {M : ℕ} (hM : 2 < M) :
    colorHamiltonian M (1 / (M : ℝ)) = twoClassHamiltonian (2 / (M : ℝ)) := by
  have hm : 2 < (M : ℝ) := by exact_mod_cast hM
  have hm0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [← two_class_source_matrix (M : ℝ) hm]
  have h00 : (colorRoot M 0 : ℂ) * (colorRoot M 0 : ℂ) = 2 := by
    exact_mod_cast (show colorRoot M 0 * colorRoot M 0 = 2 by
      simpa [pow_two, cliqueColorSize] using color_root_sq M 0)
  have h11 : (colorRoot M 1 : ℂ) * (colorRoot M 1 : ℂ) = (M : ℂ) - 2 := by
    have h : colorRoot M 1 * colorRoot M 1 = (M : ℝ) - 2 := by
      simpa only [pow_two, cliqueColorSize, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        Nat.cast_sub (show 2 ≤ M by omega), Nat.cast_ofNat] using color_root_sq M 1
    exact_mod_cast h
  have h01 : (colorRoot M 0 : ℂ) * (colorRoot M 1 : ℂ) =
      (Real.sqrt (2 * ((M : ℝ) - 2)) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp [colorRoot, cliqueColorSize, Nat.cast_sub (show 2 ≤ M by omega),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h10 : (colorRoot M 1 : ℂ) * (colorRoot M 0 : ℂ) =
      (Real.sqrt (2 * ((M : ℝ) - 2)) : ℂ) := by rw [mul_comm, h01]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colorHamiltonian, colorAdjacency, h00, h11, h01, h10, Matrix.smul_apply]
  field_simp [hm0]
  ring

/-- Rectangular exponential intertwining on the real vertex indexing, transported
through a finite index equivalence to the existing finite-matrix theorem. -/
private theorem exp_intertwine_vertex {M : ℕ}
    (A : Matrix (Vertex M) (Vertex M) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Vertex M) (Fin 2) ℂ) (h : A * U = U * B) :
    NormedSpace.exp A * U = U * NormedSpace.exp B := by
  let e := (Fintype.equivFin (Vertex M)).symm
  have h' : A.submatrix e e * U.submatrix e id = U.submatrix e id * B := by
    rw [Matrix.submatrix_mul_equiv A U e e id, h]
    simpa using (Matrix.submatrix_mul_equiv U B e (Equiv.refl (Fin 2)) id).symm
  have he := Qatlib.Papers.QHamDescent23.MainResults.Subspace.exp_intertwine _ _ _ h'
  have hexp : NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
    have hc : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e.symm) := by
      change Continuous (fun X : Matrix (Vertex M) (Vertex M) ℂ =>
        Matrix.reindex e.symm e.symm X)
      fun_prop
    exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e.symm) hc A).symm
  rw [hexp, Matrix.submatrix_mul_equiv _ _ e e id] at he
  have hr := Matrix.submatrix_mul_equiv U (NormedSpace.exp B) e (Equiv.refl (Fin 2)) id
  have hresult : (NormedSpace.exp A * U).submatrix e id =
      (U * NormedSpace.exp B).submatrix e id := by
    exact he.trans (by simpa using hr)
  ext x j
  have hx := congrArg (fun T => T (e.symm x) j) hresult
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] using hx

/-- Evolving the physical uniform initial state equals the embedding of the
corresponding reduced evolved state at every real time. -/
theorem resonant_vertex_evolution {M : ℕ} (hM : 2 < M) (marks : Marking M) (time : ℝ) :
    HamiltonianEvolution (hamiltonian marks (1 / (M : ℝ))) time *ᵥ uniformVertexState M =
      colorBasis marks *ᵥ (HamiltonianEvolution (twoClassHamiltonian (2 / (M : ℝ))) time
        *ᵥ twoClassStart (2 / (M : ℝ))) := by
  have h := hamiltonian_color_basis hM marks (1 / (M : ℝ))
  rw [resonant_color_hamiltonian hM] at h
  let s := -Complex.I * (time : ℂ)
  have hs : (s • hamiltonian marks (1 / (M : ℝ))) * colorBasis marks =
      colorBasis marks * (s • twoClassHamiltonian (2 / (M : ℝ))) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h]
  have he := exp_intertwine_vertex _ _ _ hs
  rw [← color_basis_initial hM marks, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    HamiltonianEvolution, HamiltonianEvolution]
  exact congrArg (fun T => T *ᵥ twoClassStart (2 / (M : ℝ))) he

/-- Exact marked success probability from the uniform state of the full simplex graph. -/
theorem vertex_probability {M : ℕ} (hM : 2 < M) (marks : Marking M) (time : ℝ) :
    let p := 2 / (M : ℝ)
    MeasureProb (HamiltonianEvolution (hamiltonian marks (1 / (M : ℝ))) time *ᵥ uniformVertexState M)
      (colorEvent marks 0) =
      Real.sin (Real.sqrt p * time) ^ 2 + p * Real.cos (Real.sqrt p * time) ^ 2 := by
  have hmr : 2 < (M : ℝ) := by exact_mod_cast hM
  dsimp only
  rw [resonant_vertex_evolution hM marks, measure_color_basis hM]
  exact two_class_probability _ _ (by positivity)
    ((div_le_one (by linarith : 0 < (M : ℝ))).2 hmr.le)

/-- At the source runtime, measuring the actual vertex of the Figure 7a search
finds a marked vertex with probability one. -/
theorem vertex_transfer_time {M : ℕ} (hM : 2 < M) (marks : Marking M) :
    MeasureProb (HamiltonianEvolution (hamiltonian marks (1 / (M : ℝ)))
      (Real.pi / 2 * Real.sqrt ((M : ℝ) / 2)) *ᵥ uniformVertexState M)
      (colorEvent marks 0) = 1 := by
  rw [resonant_vertex_evolution hM marks, measure_color_basis hM]
  exact two_class_transfer_time (M : ℝ) (by exact_mod_cast hM)

/-- The cyclic red-bridge layout pictured in Figure 7a has unit marked success. -/
theorem cycle_vertex_transfer_time (M : ℕ) (hM : 2 < M) :
    MeasureProb (HamiltonianEvolution (hamiltonian (cycleMarking M hM) (1 / (M : ℝ)))
      (Real.pi / 2 * Real.sqrt ((M : ℝ) / 2)) *ᵥ uniformVertexState M)
      (colorEvent (cycleMarking M hM) 0) = 1 :=
  vertex_transfer_time hM (cycleMarking M hM)

end Qatlib.Papers.WongMultimark16.FigureSevenGraph
