/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Planted Rayleigh quotients and spectral overlap for Kikuchi matrices

[QuarticPlant24], Definition 19, Fact 30, and Propositions 32, 33, 46, and 49
([arXiv v2](https://arxiv.org/abs/2406.19378v2)).
The vertices are the ℓ-element subsets of the ground set, and an entry of the
weighted adjacency matrix is the weight of the symmetric difference. We prove the
planted Rayleigh identity with finite matching counts and bound the squared Euclidean
mass at a spectral cutoff using a Rayleigh lower bound and a spectral upper bound.
The binomial evaluation of the matching counts, random-instance concentration, and
the construction of the separate guiding state are outside this development.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped symmDiff RealInnerProductSpace Matrix.Norms.L2Operator

namespace Qatlib.Papers.QuarticPlant24.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex type of the ℓ-th Kikuchi graph. -/
abbrev KikuchiVertex (V : Type*) (ℓ : ℕ) :=
  {T : Finset V // T.card = ℓ}

/-- The parity of the spin assignment on a set of variables. -/
def spinParity (z : V → ℝ) (S : Finset V) : ℝ := ∏ i ∈ S, z i

/-- The real weighted Kikuchi matrix, with repeated constraints aggregated into their
common set weight and off-arity weights set to zero by the caller. -/
def kikuchiMatrix (ℓ : ℕ) (w : Finset V → ℝ) :
    Matrix (KikuchiVertex V ℓ) (KikuchiVertex V ℓ) ℝ :=
  fun T U => w (T.val ∆ U.val)

/-- Symmetric difference makes the weighted Kikuchi matrix real Hermitian. -/
theorem is_hermitian_kikuchi_matrix (ℓ : ℕ) (w : Finset V → ℝ) :
    (kikuchiMatrix ℓ w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro T U
  simp [kikuchiMatrix, symmDiff_comm U.val T.val]

/-- The planted vector of Notation 21 in Euclidean coordinates, with each
square-free spin monomial divided by the square root of the number of vertices. -/
noncomputable def plantedVector (ℓ : ℕ) (z : V → ℝ) :
    EuclideanSpace ℝ (KikuchiVertex V ℓ) :=
  WithLp.toLp 2 fun T => spinParity z T.val / Real.sqrt (Fintype.card (KikuchiVertex V ℓ))

/-- The number of ordered endpoint pairs of the Kikuchi matching for a set of variables.
Each undirected edge for a nonempty set contributes twice. -/
def matchingCount (ℓ : ℕ) (S : Finset V) : ℕ :=
  ((univ : Finset (KikuchiVertex V ℓ × KikuchiVertex V ℓ)).filter
    (fun p => p.1.val ∆ p.2.val = S)).card

omit [Fintype V] [DecidableEq V] in
/-- Products of spins square to one because every spin squares to one. -/
private theorem spin_parity_sq {z : V → ℝ} (hz : ∀ i, z i ^ 2 = 1) (S : Finset V) :
    spinParity z S ^ 2 = 1 := by
  unfold spinParity
  rw [pow_two, ← Finset.prod_mul_distrib]
  simp only [← pow_two, hz, Finset.prod_const_one]

omit [Fintype V] in
/-- On a matching edge the endpoint spin monomials multiply to the clause parity,
as each variable in the intersection contributes its square. -/
private theorem spin_parity_mul {z : V → ℝ} (hz : ∀ i, z i ^ 2 = 1) (T U : Finset V) :
    spinParity z T * spinParity z U = spinParity z (T ∆ U) := by
  have hT := Finset.prod_inter_mul_prod_sdiff T U z
  have hU := Finset.prod_inter_mul_prod_sdiff U T z
  rw [Finset.inter_comm U T] at hU
  change spinParity z (T ∩ U) * spinParity z (T \ U) = spinParity z T at hT
  change spinParity z (T ∩ U) * spinParity z (U \ T) = spinParity z U at hU
  have hdisj : Disjoint (T \ U) (U \ T) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hdiff : spinParity z (T ∆ U) = spinParity z (T \ U) * spinParity z (U \ T) := by
    simp only [spinParity, Finset.symmDiff_def, Finset.prod_union hdisj]
  rw [← hT, ← hU, hdiff]
  calc
    _ = spinParity z (T ∩ U) ^ 2 * (spinParity z (T \ U) * spinParity z (U \ T)) := by ring
    _ = _ := by rw [spin_parity_sq hz, one_mul]

omit [DecidableEq V] in
/-- The normalized planted vector has Euclidean norm one on every nonempty slice. -/
theorem norm_planted_vector {ℓ : ℕ} [Nonempty (KikuchiVertex V ℓ)] {z : V → ℝ}
    (hz : ∀ i, z i ^ 2 = 1) : ‖plantedVector ℓ z‖ = 1 := by
  have hcard : 0 < (Fintype.card (KikuchiVertex V ℓ) : ℝ) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]
  change (∑ T : KikuchiVertex V ℓ,
    (spinParity z T.val / Real.sqrt (Fintype.card (KikuchiVertex V ℓ))) ^ 2) = 1
  simp only [div_pow, spin_parity_sq hz, Real.sq_sqrt hcard.le, sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hcard.ne'

/-- The planted Rayleigh value is a signed weight sum over clause sets, with each
clause weighted by its ordered matching count divided by the number of vertices.
This is the deterministic identity underlying Fact 30 and Equation (D11). -/
theorem planted_rayleigh_eq_matching_sum {ℓ : ℕ} [Nonempty (KikuchiVertex V ℓ)] {z : V → ℝ}
    (hz : ∀ i, z i ^ 2 = 1) (w : Finset V → ℝ) :
    ⟪plantedVector ℓ z, (kikuchiMatrix ℓ w).toEuclideanLin (plantedVector ℓ z)⟫ =
      (∑ S : Finset V, (matchingCount ℓ S : ℝ) * (w S * spinParity z S)) /
        Fintype.card (KikuchiVertex V ℓ) := by
  let N : ℝ := Fintype.card (KikuchiVertex V ℓ)
  have hN : 0 < N := by positivity
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, plantedVector, dotProduct,
    Matrix.mulVec, Finset.sum_mul]
  calc
    _ = ∑ T : KikuchiVertex V ℓ, ∑ U : KikuchiVertex V ℓ,
        (w (T.val ∆ U.val) * spinParity z (T.val ∆ U.val)) / N := by
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => ?_
      rw [← spin_parity_mul hz]
      change w _ * (spinParity z U.val / Real.sqrt N) *
        (spinParity z T.val / Real.sqrt N) = _
      rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hN.le]
      ring
    _ = _ := by
      simp_rw [← Finset.sum_div]
      rw [← Fintype.sum_prod_type']
      congr 1
      rw [← Finset.sum_fiberwise' univ (fun p : KikuchiVertex V ℓ × KikuchiVertex V ℓ =>
        p.1.val ∆ p.2.val) (fun S => w S * spinParity z S)]
      simp [matchingCount, nsmul_eq_mul]

section Spectrum

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- The upper spectral weight is the squared Euclidean length retained by the
orthogonal projection onto the span of eigenvectors with eigenvalue at least `t`. -/
noncomputable def cutoffMass (hA : A.IsHermitian) (t : ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i ∈ univ.filter (fun i => t ≤ hA.eigenvalues i), ⟪hA.eigenvectorBasis i, x⟫ ^ 2

/-- In the orthonormal eigenbasis, the quadratic form is the first spectral moment. -/
private theorem rayleigh_eq_spectral_sum (hA : A.IsHermitian) (x : EuclideanSpace ℝ I) :
    ⟪x, A.toEuclideanLin x⟫ =
      ∑ i, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, x⟫ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hb (i : I) : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
    apply PiLp.ext
    intro j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have hAx : A.toEuclideanLin x = ∑ i, b.repr x i • (hA.eigenvalues i • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hb]
  rw [hAx, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_smul_right, OrthonormalBasis.repr_apply_apply]
  rw [real_inner_comm x (b i)]
  ring

/-- The absolute value of every eigenvalue is bounded by the true ℓ² operator norm. -/
theorem abs_eigenvalue_le_operator_norm (hA : A.IsHermitian) (i : I) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (hA.eigenvectorBasis i)
  rw [hA.mulVec_eigenvectorBasis] at h
  change ‖hA.eigenvalues i • hA.eigenvectorBasis i‖ ≤
    ‖A‖ * ‖hA.eigenvectorBasis i‖ at h
  simpa [norm_smul, Real.norm_eq_abs, hA.eigenvectorBasis.orthonormal.1 i] using h

/-- A unit vector's quadratic form is at most some eigenvalue of the matrix,
giving the variational step of Propositions 32 and 46. -/
theorem exists_eigenvalue_ge_rayleigh (hA : A.IsHermitian) (x : EuclideanSpace ℝ I)
    (hx : ‖x‖ = 1) : ∃ i, ⟪x, A.toEuclideanLin x⟫ ≤ hA.eigenvalues i := by
  classical
  have hw : ∑ i, ⟪hA.eigenvectorBasis i, x⟫ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.sum_sq_inner_right, hx, one_pow]
  by_contra! h
  have hpos : ∃ i, 0 < ⟪hA.eigenvectorBasis i, x⟫ ^ 2 := by
    by_contra! hn
    have hz (i : I) : ⟪hA.eigenvectorBasis i, x⟫ ^ 2 = 0 :=
      le_antisymm (hn i) (sq_nonneg _)
    simp [hz] at hw
  obtain ⟨i, hi⟩ := hpos
  have hlt := Finset.sum_lt_sum
    (s := (univ : Finset I))
    (fun j _ => mul_le_mul_of_nonneg_right (h j).le (sq_nonneg ⟪hA.eigenvectorBasis j, x⟫))
    ⟨i, mem_univ i, mul_lt_mul_of_pos_right (h i) hi⟩
  rw [← rayleigh_eq_spectral_sum, ← Finset.mul_sum, hw, mul_one] at hlt
  exact (lt_irrefl _) hlt

/-- For a unit vector with a Rayleigh value at least `t + gap` and a uniform
eigenvalue cap `M > t`, the squared weight at or above `t` is at least
`gap / (M - t)`. This is the deterministic spectral step in Propositions 33 and 49. -/
theorem cutoff_mass_ge_of_rayleigh (hA : A.IsHermitian) (x : EuclideanSpace ℝ I)
    (hx : ‖x‖ = 1) {t gap M : ℝ} (ht : t < M)
    (hcap : ∀ i, hA.eigenvalues i ≤ M)
    (hgap : t + gap ≤ ⟪x, A.toEuclideanLin x⟫) :
    gap / (M - t) ≤ cutoffMass hA t x := by
  classical
  let w (i : I) := ⟪hA.eigenvectorBasis i, x⟫ ^ 2
  have hw : ∑ i, w i = 1 := by
    rw [hA.eigenvectorBasis.sum_sq_inner_right, hx, one_pow]
  have hbound : ∑ i, hA.eigenvalues i * w i ≤
      ∑ i, (t * w i + if t ≤ hA.eigenvalues i then (M - t) * w i else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hcap i]) (sq_nonneg _)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
  rw [← rayleigh_eq_spectral_sum hA x, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw, mul_one, ← Finset.sum_filter, ← Finset.mul_sum] at hbound
  rw [div_le_iff₀ (sub_pos.mpr ht), mul_comm]
  change gap ≤ (M - t) * (∑ i ∈ univ.filter (fun i => t ≤ hA.eigenvalues i), w i)
  linarith

end Spectrum

end Qatlib.Papers.QuarticPlant24.MainResults
