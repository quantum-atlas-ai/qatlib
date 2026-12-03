/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FastPoisson19.DirichletModes
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The orthogonal Dirichlet sine transform and evolution

Equation (4) of [Wang et al., *Quantum Fast Poisson Solver: the algorithm
and modular circuit design*, arXiv:1910.09756v1](https://arxiv.org/pdf/1910.09756v1).
The mode and Laplacian definitions come from the pinned Dirichlet module.
The finite cosine sum gives exact normalization, and symmetry plus distinct
eigenvalues gives orthogonality. Matrix exponential conjugation then gives
the exact evolution, with arbitrary complex time coefficient.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Matrix
open Qatlib.Papers.FastPoisson19.DirichletModes

namespace Qatlib.Papers.FastPoisson19.SineTransform

noncomputable section

/-- The literal real sine-transform matrix whose columns are the source modes. -/
def sineTransform (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i j => vector N j i

private def angle (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)

private theorem angle_bounds {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    0 < angle N j ∧ angle N j < Real.pi := by
  have hj : j.val + 1 < N := by have := j.isLt; omega
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨by unfold angle; positivity, ?_⟩
  apply (div_lt_iff₀ hn).2
  have hj' : ((j.val + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hj
  nlinarith [mul_lt_mul_of_pos_right hj' Real.pi_pos]

private theorem value_strictMono {N : ℕ} (hN : 2 ≤ N) : StrictMono (value N) := by
  intro i j hij
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hangle : angle N i < angle N j := by
    have hcast : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_lt_succ (show i.val < j.val from hij))
    unfold angle
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcast Real.pi_pos) hn
  have hi := angle_bounds hN i
  have hj := angle_bounds hN j
  have hsin := Real.strictMonoOn_sin
    (show angle N i / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hi.1, Real.pi_pos], by linarith [hi.2]⟩)
    (show angle N j / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hj.1, Real.pi_pos], by linarith [hj.2]⟩) (by linarith)
  have hsin_pos : 0 < Real.sin (angle N i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hi.1]) (by linarith [hi.2, Real.pi_pos])
  change 4 * (N : ℝ) ^ 2 * Real.sin (angle N i / 2) ^ 2 <
    4 * (N : ℝ) ^ 2 * Real.sin (angle N j / 2) ^ 2
  apply mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hsin)
    (show 0 < Real.sin (angle N j / 2) + Real.sin (angle N i / 2) by linarith)]

private theorem sin_sq_sum {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    (∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * angle N j) ^ 2) = (N : ℝ) / 2 := by
  let θ := angle N j
  have hθ := angle_bounds hN j
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hturn : (N : ℝ) * (2 * θ) / 2 = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [θ, angle]
    field_simp
  have hsum := Real.sin_mul_sum_cos N (2 * θ) 0
  rw [hturn, Real.sin_nat_mul_pi, zero_mul] at hsum
  have hhalf : 2 * θ / 2 = θ := by ring
  rw [hhalf] at hsum
  have hcos : (∑ k ∈ Finset.range N, Real.cos (2 * ((k : ℝ) * θ))) = 0 := by
    have hzero := (mul_eq_zero.mp hsum).resolve_left hsin
    convert hzero using 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ring
  change (∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * θ) ^ 2) = _
  calc
    _ = ∑ k ∈ Finset.range N, (1 - Real.cos (2 * ((k : ℝ) * θ))) / 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.cos_two_mul_eq_one_sub]
      ring
    _ = (N : ℝ) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hcos, sub_zero]
      simp

private theorem vector_dot_self {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    vector N j ⬝ᵥ vector N j = 1 := by
  let f : ℕ → ℝ := fun k => Real.sin ((k : ℝ) * angle N j) ^ 2
  have hzero : f 0 = 0 := by simp [f]
  have hsucc : N - 1 + 1 = N := by omega
  have hshift : (∑ k : Fin (N - 1), f (k.val + 1)) = (N : ℝ) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1))]
    have h := Finset.sum_range_succ' f (N - 1)
    simp only [hsucc, hzero, add_zero] at h
    rw [← h]
    exact sin_sq_sum hN j
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    _ = (Real.sqrt (2 / (N : ℝ))) ^ 2 * ∑ k : Fin (N - 1), f (k.val + 1) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold vector f angle
      ring
    _ = 1 := by rw [hshift, Real.sq_sqrt (by positivity)]; field_simp

private theorem vector_dot_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin (N - 1)} (hij : i ≠ j) :
    vector N i ⬝ᵥ vector N j = 0 := by
  have hsym := actual_source_symmetric N hN
  have heq : vector N i ⬝ᵥ (matrix N *ᵥ vector N j) =
      (matrix N *ᵥ vector N i) ⬝ᵥ vector N j := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change (matrix N)ᵀ = matrix N at hsym
    rw [hsym]
  rw [actual_source_mulVec N hN i, actual_source_mulVec N hN j, dotProduct_smul,
    smul_dotProduct] at heq
  have hne : value N i ≠ value N j := (value_strictMono hN).injective.ne hij
  have hz : (value N j - value N i) * (vector N i ⬝ᵥ vector N j) = 0 := by
    simpa only [smul_eq_mul, sub_mul, sub_eq_zero] using heq
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.symm)

/-- The source sine transform has orthonormal columns at every grid size. -/
theorem sineTransform_orthogonal (N : ℕ) (hN : 2 ≤ N) :
    (sineTransform N)ᵀ * sineTransform N = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change vector N i ⬝ᵥ vector N j = _
  by_cases hij : i = j
  · subst j
    simpa using vector_dot_self hN i
  · simpa [hij] using vector_dot_ne hN hij

/-- The real sine transform is symmetric, as both mode indices occur
multiplicatively inside the same angle. -/
theorem sineTransform_transpose (N : ℕ) : (sineTransform N)ᵀ = sineTransform N := by
  ext i j
  change vector N i j = vector N j i
  unfold vector
  congr 2
  ring

/-- The orthogonal, symmetric sine transform is an involution. -/
theorem sineTransform_sq (N : ℕ) (hN : 2 ≤ N) :
    sineTransform N * sineTransform N = 1 := by
  simpa only [sineTransform_transpose] using sineTransform_orthogonal N hN

/-- The given Dirichlet matrix is exactly diagonalized by the sine transform. -/
theorem sineTransform_diagonalizes (N : ℕ) (hN : 2 ≤ N) :
    matrix N = sineTransform N * Matrix.diagonal (value N) * sineTransform N := by
  have heigen : matrix N * sineTransform N = sineTransform N * Matrix.diagonal (value N) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (matrix N *ᵥ vector N j) i = vector N j i * value N j
    rw [actual_source_mulVec N hN j, Pi.smul_apply, smul_eq_mul, mul_comm]
  calc
    matrix N = matrix N * (sineTransform N * sineTransform N) := by
      rw [sineTransform_sq N hN, mul_one]
    _ = _ := by rw [← mul_assoc, heigen]

/-- Equation (4) over the complex numbers. Taking the scalar to be `I * t`
gives the exact Dirichlet Hamiltonian evolution. -/
theorem sineTransform_exponential (N : ℕ) (hN : 2 ≤ N) (z : ℂ) :
    NormedSpace.exp (z • (matrix N).map Complex.ofRealHom) =
      (sineTransform N).map Complex.ofRealHom *
        Matrix.diagonal (fun j => NormedSpace.exp (z * Complex.ofRealHom (value N j))) *
        (sineTransform N).map Complex.ofRealHom := by
  let S := (sineTransform N).map Complex.ofRealHom
  have hSq : S * S = 1 := by
    simpa only [S, Matrix.map_mul,
      Matrix.map_one Complex.ofRealHom (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)]
      using
      congrArg (fun A => A.map Complex.ofRealHom) (sineTransform_sq N hN)
  have hRealDiag : (matrix N).map Complex.ofRealHom =
      S * Matrix.diagonal (fun j => Complex.ofRealHom (value N j)) * S := by
    simpa only [S, Matrix.map_mul, Matrix.diagonal_map (map_zero Complex.ofRealHom)] using
      congrArg (fun A => A.map Complex.ofRealHom) (sineTransform_diagonalizes N hN)
  have hzdiag : z • (Matrix.diagonal (fun j => Complex.ofRealHom (value N j))) =
      Matrix.diagonal (fun j => z * Complex.ofRealHom (value N j)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, smul_eq_mul]
  have hscaled : z • (matrix N).map Complex.ofRealHom =
      S * Matrix.diagonal (fun j => z * Complex.ofRealHom (value N j)) * S := by
    rw [hRealDiag, ← smul_mul_assoc, ← mul_smul_comm, hzdiag]
  let U : (Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ)ˣ := ⟨S, S, hSq, hSq⟩
  have h := Matrix.exp_units_conj U (Matrix.diagonal (fun j => z * Complex.ofRealHom (value N j)))
  change NormedSpace.exp (S * Matrix.diagonal (fun j => z * Complex.ofRealHom (value N j)) * S) =
    S * NormedSpace.exp (Matrix.diagonal (fun j => z * Complex.ofRealHom (value N j))) * S at h
  rw [hscaled, h, Matrix.exp_diagonal, Pi.exp_def]

end
end Qatlib.Papers.FastPoisson19.SineTransform
