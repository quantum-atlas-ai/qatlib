/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass and stiffness bounds on a uniform interval mesh

Piecewise affine Dirichlet elements on the unit interval have mass comparable
to `h` times the squared coefficient norm. Their assembled stiffness matrix
has Rayleigh bounds `h` and `4/h`. The discrete Poincaré inequality supplies
the lower bound and converts a coefficient residual to a solution error.
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.FiniteElements.MeshErrors

open scoped BigOperators Matrix

/-- The spacing of the uniform unit-interval mesh with `n` interior nodes. -/
def meshSpacing (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The mesh spacing is always positive. -/
theorem meshSpacing_pos (n : ℕ) : 0 < meshSpacing n := by
  unfold meshSpacing
  positivity

/-- The coefficient at a node, extended by zero at the Dirichlet endpoints. -/
def nodeValue {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if k = i.val + 1 then u i else 0

/-- The left endpoint is zero. -/
@[simp] theorem nodeValue_zero {n : ℕ} (u : Fin n → ℝ) : nodeValue u 0 = 0 := by
  simp [nodeValue]

/-- The right endpoint is zero. -/
@[simp] theorem nodeValue_right {n : ℕ} (u : Fin n → ℝ) : nodeValue u (n + 1) = 0 := by
  unfold nodeValue
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right]
  intro h
  exact (Nat.ne_of_lt i.isLt (Nat.add_right_cancel h).symm).elim

/-- The extension recovers the coefficient at an interior node. -/
@[simp] theorem nodeValue_interior {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    nodeValue u (i.val + 1) = u i := by
  classical
  have h (j : Fin n) : i.val + 1 = j.val + 1 ↔ i = j :=
    ⟨fun e => Fin.ext (Nat.add_right_cancel e), fun e => by rw [e]⟩
  simp only [nodeValue, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The squared Euclidean norm of the coefficient vector. -/
def coefficientMass {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i, u i ^ 2

/-- Forward differences across the physical mesh elements. -/
def edgeDifference {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  nodeValue u (k + 1) - nodeValue u k

/-- The unscaled sum of squared element differences. -/
def edgeEnergy {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), edgeDifference u k ^ 2

/-- Summing the squares of the element left endpoints counts the interior coefficients. -/
private theorem sum_left_nodes {n : ℕ} (u : Fin n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), nodeValue u k ^ 2 = coefficientMass u := by
  rw [Finset.sum_range_succ']
  simp [← Fin.sum_univ_eq_sum_range, coefficientMass]

/-- Summing the squares of the element right endpoints counts the interior coefficients. -/
private theorem sum_right_nodes {n : ℕ} (u : Fin n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), nodeValue u (k + 1) ^ 2 = coefficientMass u := by
  rw [Finset.sum_range_succ]
  simp [← Fin.sum_univ_eq_sum_range, coefficientMass]

/-- The reference element mass is the integral of the square of its affine interpolant. -/
theorem reference_element_mass (a b : ℝ) :
    (∫ t : ℝ in 0..1, (a + (b - a) * t) ^ 2) = (a ^ 2 + a * b + b ^ 2) / 3 := by
  let p := fun t : ℝ => a ^ 2 * t + a * (b - a) * t ^ 2 + (b - a) ^ 2 / 3 * t ^ 3
  have hderiv (t : ℝ) : HasDerivAt p ((a + (b - a) * t) ^ 2) t := by
    have h := (((hasDerivAt_id t).const_mul (a ^ 2)).add
        (((hasDerivAt_id t).pow 2).const_mul (a * (b - a)))).add
        (((hasDerivAt_id t).pow 3).const_mul ((b - a) ^ 2 / 3))
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := p) (fun t _ => hderiv t)
    ((show Continuous (fun t : ℝ => (a + (b - a) * t) ^ 2) by fun_prop).intervalIntegrable 0 1)]
  dsimp [p]
  ring

/-- The assembled mass of the piecewise affine function, with the element Jacobian `h`. -/
def assembledMass {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  meshSpacing n * ∑ k ∈ Finset.range (n + 1),
    (∫ t : ℝ in 0..1, (nodeValue u k + (edgeDifference u k) * t) ^ 2)

/-- The hat basis has mass stability constants `h/3` and `h` in the coefficient norm. -/
theorem mass_stability {n : ℕ} (u : Fin n → ℝ) :
    meshSpacing n / 3 * coefficientMass u ≤ assembledMass u ∧
      assembledMass u ≤ meshSpacing n * coefficientMass u := by
  have hsum : (∑ k ∈ Finset.range (n + 1), (nodeValue u k ^ 2 + nodeValue u (k + 1) ^ 2)) =
      2 * coefficientMass u := by
    rw [Finset.sum_add_distrib, sum_left_nodes, sum_right_nodes]
    ring
  unfold assembledMass
  simp only [edgeDifference, reference_element_mass]
  constructor
  · calc
      _ = meshSpacing n * (∑ k ∈ Finset.range (n + 1),
          (nodeValue u k ^ 2 + nodeValue u (k + 1) ^ 2) / 6) := by
        rw [← Finset.sum_div, hsum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
        nlinarith [sq_nonneg (nodeValue u k + nodeValue u (k + 1))]) (meshSpacing_pos n).le
  · calc
      _ ≤ meshSpacing n * (∑ k ∈ Finset.range (n + 1),
          (nodeValue u k ^ 2 + nodeValue u (k + 1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
          nlinarith [sq_nonneg (nodeValue u (k + 1) - nodeValue u k)]) (meshSpacing_pos n).le
      _ = _ := by rw [← Finset.sum_div, hsum]; ring

/-- The discrete Poincaré estimate on a path with zero left endpoint. -/
theorem coefficientMass_le_edgeEnergy {n : ℕ} (u : Fin n → ℝ) :
    coefficientMass u ≤ ((n : ℝ) + 1) ^ 2 * edgeEnergy u := by
  have hE : 0 ≤ edgeEnergy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (i : Fin n) : u i ^ 2 ≤ ((n : ℝ) + 1) * edgeEnergy u := by
    have htel : (∑ k ∈ Finset.range (i.val + 1), edgeDifference u k) = u i := by
      rw [show (∑ k ∈ Finset.range (i.val + 1), edgeDifference u k) =
        nodeValue u (i.val + 1) - nodeValue u 0 from Finset.sum_range_sub _ _]
      simp
    have hcs : u i ^ 2 ≤ (↑(i.val + 1) : ℝ) *
        ∑ k ∈ Finset.range (i.val + 1), edgeDifference u k ^ 2 := by
      simpa [htel, mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range (i.val + 1))
          (edgeDifference u) (fun _ => (1 : ℝ))
    apply hcs.trans
    have hcard : (↑(i.val + 1) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ i.isLt.le
    have hsub : ∑ k ∈ Finset.range (i.val + 1), edgeDifference u k ^ 2 ≤ edgeEnergy u :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ i.isLt.le)) fun _ _ _ => sq_nonneg _
    exact mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  calc
    coefficientMass u ≤ ∑ _i : Fin n, ((n : ℝ) + 1) * edgeEnergy u :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) hE]

/-- The squared differences are at most four times the squared coefficient norm. -/
theorem edgeEnergy_le_coefficientMass {n : ℕ} (u : Fin n → ℝ) :
    edgeEnergy u ≤ 4 * coefficientMass u := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * (nodeValue u k ^ 2 + nodeValue u (k + 1) ^ 2) :=
      Finset.sum_le_sum fun k _ => by
        unfold edgeDifference
        nlinarith [sq_nonneg (nodeValue u (k + 1) + nodeValue u k)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_left_nodes, sum_right_nodes]
      ring

/-- The signed incidence matrix from interior nodes to oriented mesh elements. -/
def incidence (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun k i => (if k.val + 1 = i.val + 1 then 1 else 0) -
    (if k.val = i.val + 1 then 1 else 0)

/-- Matrix multiplication with the incidence matrix gives the element differences. -/
theorem incidence_mulVec {n : ℕ} (u : Fin n → ℝ) (k : Fin (n + 1)) :
    (incidence n *ᵥ u) k = edgeDifference u k.val := by
  simp [incidence, Matrix.mulVec, dotProduct, edgeDifference, nodeValue, sub_mul,
    Finset.sum_sub_distrib, ite_mul]

/-- Assembly of the constant-coefficient Dirichlet stiffness matrix. -/
def stiffness (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (meshSpacing n)⁻¹ • ((incidence n)ᵀ * incidence n)

/-- The assembled stiffness matrix is real symmetric. -/
theorem stiffness_hermitian (n : ℕ) : (stiffness n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (stiffness n)ᵀ = stiffness n
  simp [stiffness, Matrix.transpose_mul]

/-- The stiffness quadratic form is the sum of squared element gradients times element length. -/
theorem stiffness_form {n : ℕ} (u : Fin n → ℝ) :
    u ⬝ᵥ (stiffness n *ᵥ u) = (meshSpacing n)⁻¹ * edgeEnergy u := by
  rw [stiffness, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul]
  simp only [dotProduct, incidence_mulVec, ← pow_two]
  rw [Fin.sum_univ_eq_sum_range (fun k => edgeDifference u k ^ 2)]
  rfl

/-- The assembled stiffness has scale-explicit lower and upper Rayleigh bounds. -/
theorem stiffness_rayleigh {n : ℕ} (u : Fin n → ℝ) :
    meshSpacing n * coefficientMass u ≤ u ⬝ᵥ (stiffness n *ᵥ u) ∧
      u ⬝ᵥ (stiffness n *ᵥ u) ≤ (4 * (meshSpacing n)⁻¹) * coefficientMass u := by
  rw [stiffness_form]
  constructor
  · calc
      _ ≤ meshSpacing n * (((n : ℝ) + 1) ^ 2 * edgeEnergy u) :=
        mul_le_mul_of_nonneg_left (coefficientMass_le_edgeEnergy u) (meshSpacing_pos n).le
      _ = _ := by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [meshSpacing, inv_inv, pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · calc
      _ ≤ (meshSpacing n)⁻¹ * (4 * coefficientMass u) :=
        mul_le_mul_of_nonneg_left (edgeEnergy_le_coefficientMass u) (inv_nonneg.mpr (meshSpacing_pos n).le)
      _ = _ := by ring

/-- Every nonzero coefficient vector has positive squared mass. -/
theorem coefficientMass_pos {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < coefficientMass u := by
  classical
  have hex : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hex
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

/-- Any stiffness eigenvalue lies between `h` and `4/h`. -/
theorem stiffness_eigenvalue_bounds {n : ℕ} {u : Fin n → ℝ} {value : ℝ}
    (hu : u ≠ 0) (he : stiffness n *ᵥ u = value • u) :
    meshSpacing n ≤ value ∧ value ≤ 4 * (meshSpacing n)⁻¹ := by
  have h := stiffness_rayleigh u
  have hdot : u ⬝ᵥ u = coefficientMass u := by simp [dotProduct, coefficientMass, pow_two]
  rw [he, dotProduct_smul, smul_eq_mul, hdot] at h
  exact ⟨le_of_mul_le_mul_right h.1 (coefficientMass_pos hu),
    le_of_mul_le_mul_right h.2 (coefficientMass_pos hu)⟩

/-- The actual Hermitian spectrum of the assembled stiffness lies in `[h, 4/h]`. -/
theorem stiffness_spectrum_bounds (n : ℕ) (i : Fin n) :
    meshSpacing n ≤ (stiffness_hermitian n).eigenvalues i ∧
      (stiffness_hermitian n).eigenvalues i ≤ 4 * (meshSpacing n)⁻¹ := by
  let h := stiffness_hermitian n
  exact stiffness_eigenvalue_bounds
    ((WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i))
    (h.mulVec_eigenvectorBasis i)

/-- The ratio of any two eigenvalues is bounded above by `4/h²`, in particular for
the largest and smallest eigenvalues of the finite symmetric stiffness matrix. -/
theorem stiffness_eigenvalue_ratio {n : ℕ} {u v : Fin n → ℝ} {lo hi : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hlo : stiffness n *ᵥ u = lo • u) (hhi : stiffness n *ᵥ v = hi • v) :
    hi / lo ≤ 4 / meshSpacing n ^ 2 := by
  have hl := (stiffness_eigenvalue_bounds hu hlo).1
  have hh := (stiffness_eigenvalue_bounds hv hhi).2
  calc
    _ ≤ (4 * (meshSpacing n)⁻¹) / lo := div_le_div_of_nonneg_right hh ((meshSpacing_pos n).le.trans hl)
    _ ≤ (4 * (meshSpacing n)⁻¹) / meshSpacing n :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (inv_nonneg.mpr (meshSpacing_pos n).le))
        (meshSpacing_pos n) hl
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, pow_two, mul_assoc]

/-- A stiffness residual controls the squared coefficient error with factor `h⁻²`. -/
theorem stiffness_residual_bound {n : ℕ} (error : Fin n → ℝ) :
    meshSpacing n ^ 2 * coefficientMass error ≤ coefficientMass (stiffness n *ᵥ error) := by
  have hr := (stiffness_rayleigh error).1
  have hm : 0 ≤ coefficientMass error := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (error ⬝ᵥ (stiffness n *ᵥ error)) ^ 2 ≤
      coefficientMass error * coefficientMass (stiffness n *ᵥ error) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) error (stiffness n *ᵥ error)
  by_cases hz : coefficientMass error = 0
  · rw [hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hm (Ne.symm hz))
    calc
      _ = (meshSpacing n * coefficientMass error) ^ 2 := by ring
      _ ≤ (error ⬝ᵥ (stiffness n *ᵥ error)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (meshSpacing_pos n).le hm) hr 2
      _ ≤ _ := by simpa only [mul_comm] using hcs

end Qatlib.Foundations.FiniteElements.MeshErrors
