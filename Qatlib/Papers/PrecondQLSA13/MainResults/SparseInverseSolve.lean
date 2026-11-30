/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counted sparse approximate inverse iteration

The sparse approximate inverse in [CladerJacobsSprouse2013], Eqs. (10)–(11),
minimizes the residual of left preconditioning over a prescribed sparsity
pattern. We derive the real diagonal coefficient from the row residual of
Eq. (10) and certify a finite iteration under an operator contraction.
Each addressed linear term costs one read in the application model. Computing
a returned term, including a diagonal coefficient, lies outside that count.
The output is normalized in the supplied norm. Hamiltonian simulation,
quantum state preparation, and postselection remain outside the model.
-/

set_option autoImplicit false

namespace Qatlib.Papers.PrecondQLSA13.SparseInverseSolve

open scoped BigOperators

/-- The algebraic coefficient for one diagonal-pattern row. For real nonzero
rows it minimizes the squared residual of the left approximate inverse. -/
def diagonalCoefficient {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] (row : ι → 𝕜) (i : ι) : 𝕜 :=
  row i / ∑ j, row j ^ 2

/-- The row residual's quadratic form is minimized by the computed coefficient,
with the exact excess loss given by a nonnegative square. -/
theorem diagonal_coefficient_excess {ι : Type*} [Fintype ι] (row : ι → ℝ) (i : ι)
    (hrow : 0 < ∑ j, row j ^ 2) (c : ℝ) :
    (∑ j, row j ^ 2) * c ^ 2 - 2 * row i * c + 1 -
      ((∑ j, row j ^ 2) * diagonalCoefficient row i ^ 2 -
        2 * row i * diagonalCoefficient row i + 1) =
      (∑ j, row j ^ 2) * (c - diagonalCoefficient row i) ^ 2 := by
  have h : (∑ j, row j ^ 2) * diagonalCoefficient row i = row i := by
    unfold diagonalCoefficient
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hrow)]
  linear_combination (2 * (c - diagonalCoefficient row i)) * h

/-- The diagonal coefficient minimizes the actual sum of squared deviations from
the corresponding row of the identity matrix. -/
theorem diagonal_coefficient_minimizes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι → ℝ) (i : ι) (hrow : 0 < ∑ j, row j ^ 2) (c : ℝ) :
    (∑ j, (diagonalCoefficient row i * row j - if j = i then 1 else 0) ^ 2) ≤
      ∑ j, (c * row j - if j = i then 1 else 0) ^ 2 := by
  have hform (z : ℝ) :
      (∑ j, (z * row j - if j = i then 1 else 0) ^ 2) =
        (∑ j, row j ^ 2) * z ^ 2 - 2 * row i * z + 1 := by
    calc
      _ = ∑ j, (z ^ 2 * row j ^ 2 + if j = i then 1 - 2 * z * row i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp only [ite_true]
          ring
        · simp only [ite_eq_right h, sub_zero, add_zero, mul_pow]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
  simp only [hform]
  have h := diagonal_coefficient_excess row i hrow c
  have hn := mul_nonneg hrow.le (sq_nonneg (c - diagonalCoefficient row i))
  linarith

/-- A sparse linear map is a list of addresses with one linear term returned per query. -/
structure SparseMap (𝕜 E : Type*) [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] where
  Address : Type
  addresses : List Address
  read : Address → E →ₗ[𝕜] E

/-- Traverse the sparse addresses, evaluating each returned linear term and counting its read. -/
def SparseMap.apply {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (p : SparseMap 𝕜 E) (x : E) : E × ℕ :=
  (p.addresses.map (fun i => p.read i x)).foldr
    (fun y acc => (y + acc.1, acc.2 + 1)) (0, 0)

/-- The result of a traversal is the application of the sum of the addressed terms. -/
def SparseMap.linear {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (p : SparseMap 𝕜 E) : E →ₗ[𝕜] E :=
  (p.addresses.map p.read).sum

/-- One traversal performs exactly one read at each address and computes the assembled map. -/
theorem sparse_apply_eq {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (p : SparseMap 𝕜 E) (x : E) :
    p.apply x = (p.linear x, p.addresses.length) := by
  unfold SparseMap.apply SparseMap.linear
  induction p.addresses with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, List.length_cons]
    rw [ih]
    simp

/-- A scalar-entry oracle implements sparse multiplication by reading one matrix
coefficient at each listed row and column address. -/
def matrixEntryMap {𝕜 ι : Type} [CommSemiring 𝕜] [DecidableEq ι]
    (entries : List (ι × ι)) (readEntry : ι → ι → 𝕜) : SparseMap 𝕜 (ι → 𝕜) :=
  ⟨ι × ι, entries, fun (i, j) =>
    readEntry i j • (LinearMap.single 𝕜 (fun _ : ι => 𝕜) i).comp (LinearMap.proj j)⟩

/-- Assemble coefficients for the supplied coordinate projections. The application ledger
charges each resulting term once, independently of the cost of accessing its row. -/
def diagonalSPAI {𝕜 E : Type*} [Field 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {ι : Type} [Fintype ι] (indices : List ι)
    (project : ι → E →ₗ[𝕜] E) (row : ι → ι → 𝕜) : SparseMap 𝕜 E :=
  ⟨ι, indices, fun i => diagonalCoefficient (row i) i • project i⟩

/-- Start at zero and repeatedly apply the correction M(b − Ay), accumulating the
lookup counts of both sparse applications in the same run. -/
def solve {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (a m : SparseMap 𝕜 E) (b : E) : ℕ → E × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := solve a m b k
    let ax := a.apply prev.1
    let step := m.apply (b - ax.1)
    (prev.1 + step.1, prev.2 + (ax.2 + step.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The raw solution error contracts geometrically and the actual read count is
exactly the number of iterations times the two address-list lengths. -/
theorem solve_error_and_queries (a m : SparseMap ℝ E) (b x : E) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hx : a.linear x = b)
    (hcontract : ∀ v : E, ‖v - m.linear (a.linear v)‖ ≤ ρ * ‖v‖) (k : ℕ) :
    ‖(solve a m b k).1 - x‖ ≤ ρ ^ k * ‖x‖ ∧
      (solve a m b k).2 = k * (a.addresses.length + m.addresses.length) := by
  induction k with
  | zero => simp [solve]
  | succ k ih =>
    unfold solve
    simp only [sparse_apply_eq]
    constructor
    · set y := (solve a m b k).1
      have he : y + m.linear (b - a.linear y) - x =
          (y - x) - m.linear (a.linear (y - x)) := by
        rw [map_sub, map_sub, ← hx, map_sub]
        abel
      rw [he]
      calc
        _ ≤ ρ * ‖y - x‖ := hcontract _
        _ ≤ ρ * (ρ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih.1 hρ
        _ = _ := by ring
    · rw [ih.2, Nat.succ_mul]

/-- Normalize the vector output by its norm. -/
noncomputable def unitVector (x : E) : E := ‖x‖⁻¹ • x

/-- With positive target norm and an error strictly below that norm, the output
normalizes to a unit vector within twice the relative raw error. -/
theorem unitVector_distance_le (x y : E) (hx : 0 < ‖x‖) (he : ‖y - x‖ < ‖x‖) :
    ‖unitVector y‖ = 1 ∧
      ‖unitVector y - unitVector x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  have hy : 0 < ‖y‖ := by
    have hd := norm_sub_norm_le x y
    rw [norm_sub_rev] at hd
    linarith
  have hinvx : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr hx.le
  refine ⟨by simp [unitVector, norm_smul, inv_mul_cancel₀ hy.ne'], ?_⟩
  have hsplit : unitVector y - unitVector x =
      (‖y‖⁻¹ - ‖x‖⁻¹) • y + ‖x‖⁻¹ • (y - x) := by
    simp only [unitVector, sub_smul, smul_sub]
    abel
  have habs : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le x y
  have hinv : |‖y‖⁻¹ - ‖x‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| * ‖x‖⁻¹ := by
    have heq : (‖y‖⁻¹ - ‖x‖⁻¹) * ‖y‖ = (‖x‖ - ‖y‖) * ‖x‖⁻¹ := by
      rw [sub_mul, sub_mul, inv_mul_cancel₀ hy.ne', mul_inv_cancel₀ hx.ne',
        mul_comm ‖y‖]
    calc
      _ = |(‖y‖⁻¹ - ‖x‖⁻¹) * ‖y‖| := by rw [abs_mul, abs_of_nonneg hy.le]
      _ = _ := by rw [heq, abs_mul, abs_of_nonneg hinvx]
  rw [hsplit]
  calc
    _ ≤ ‖(‖y‖⁻¹ - ‖x‖⁻¹) • y‖ + ‖‖x‖⁻¹ • (y - x)‖ := norm_add_le _ _
    _ = |‖x‖ - ‖y‖| * ‖x‖⁻¹ + ‖x‖⁻¹ * ‖y - x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hinvx, hinv]
    _ ≤ ‖y - x‖ * ‖x‖⁻¹ + ‖x‖⁻¹ * ‖y - x‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_right habs hinvx) _
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The same sparse execution returns a unit solution approximation within
2ρᵏ of the normalized exact solution and stays within the stated read budget
for the supplied sparse oracles. -/
theorem state_error_and_query_cost (a m : SparseMap ℝ E) (b x : E) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hx : a.linear x = b) (hxpos : 0 < ‖x‖)
    (hcontract : ∀ v : E, ‖v - m.linear (a.linear v)‖ ≤ ρ * ‖v‖)
    (k dA dM : ℕ) (hk : ρ ^ k < 1)
    (ha : a.addresses.length ≤ dA) (hm : m.addresses.length ≤ dM) :
    ‖unitVector (solve a m b k).1‖ = 1 ∧
    ‖unitVector (solve a m b k).1 - unitVector x‖ ≤ 2 * ρ ^ k ∧
    (solve a m b k).2 ≤ k * (dA + dM) := by
  obtain ⟨herr, hcost⟩ := solve_error_and_queries a m b x ρ hρ hx hcontract k
  have hlt := herr.trans_lt (mul_lt_of_lt_one_left hxpos hk)
  obtain ⟨hunit, hdist⟩ := unitVector_distance_le x (solve a m b k).1 hxpos hlt
  refine ⟨hunit, hdist.trans ?_, hcost.le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add ha hm))⟩
  rw [div_le_iff₀ hxpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left herr (by norm_num)

end Qatlib.Papers.PrecondQLSA13.SparseInverseSolve
