/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Spectrum
public import Qatlib.Papers.PrecondQLSA13.MainResults.TotalCostShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pattern least squares and the spectrum of the preconditioned matrix

Fixed source arXiv:1301.2340v4 (Clader, Jacobs, Sprouse, *Preconditioned quantum linear
system algorithm*), Eqs. (10)–(12). The sparse approximate inverse is built row by row: each
row of the left preconditioner `M` is the least-squares fit of `M A` to the identity over a
sparsity pattern, and the spectrum of `M A` is then confined to a disc about `1` whose radius
is read off from the row residuals.

* `residualRow` is the deviation of a row of `M A` from its identity row, and
  `frobeniusSq_preconditioned` is Eq. (10): the squared Frobenius norm is the sum of the
  squared row residuals.
* In the row formulation of Eq. (11), the product `m A` is fitted to the identity row.
  Expressing the row coefficients as a column gives the same residual length using `Aᵀ`.
  `extendPattern` carries the pattern coefficients. A solution of the pattern normal
  equations minimizes the squared residual with the exact excess identity. The inverse
  Gram matrix supplies a solution when it exists. The singleton pattern recovers the
  closed-form diagonal coefficient.
* Eq. (12): `eigenvalue_disc` puts every complex eigenvalue of a real matrix within `√d ε`
  of `1` when each row deviates from its identity row by at most `ε` in Euclidean length and
  in at most `d` entries; `preconditioned_eigenvalue_disc` specializes it to `M A`. For a
  symmetric `M A` with `√d ε < 1`, `preconditioned_condition_number` bounds the
  positive eigenvalue ratio of Eq. (12) by `(1 + √d ε) / (1 - √d ε)`.
* `symmetric_contraction` shows that a symmetric matrix whose real eigenvalues are all at most
  `ρ` in absolute value contracts every vector by `ρ`; `preconditioned_contraction` derives the
  contraction factor `√d ε` of the residual operator `1 - M A` from the constructed `M`, while
  `frobenius_contraction` is the symmetry-free bound by the Frobenius radius.

Everything is real and purely algebraic: no oracle, circuit or query cost is modeled, and the
contraction is a statement about the Euclidean norm of vectors, not about a circuit resource.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.PrecondQLSA13.MainResults.SparsityBand

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Row deviations of the preconditioned matrix -/

/-- Entry `j` of row `k` of `B`, measured from the `k`-th row of the identity. -/
def rowDeviation (B : Matrix ι ι ℝ) (k j : ι) : ℝ := B k j - if j = k then 1 else 0

/-- Squared Euclidean length of the deviation of row `k` of `B`. -/
def rowDeviationSq (B : Matrix ι ι ℝ) (k : ι) : ℝ := ∑ j, (rowDeviation B k j) ^ 2

/-- The entries in which row `k` of `B` deviates from the identity row. -/
def rowDeviationSupport (B : Matrix ι ι ℝ) (k : ι) : Finset ι :=
  Finset.univ.filter fun j => rowDeviation B k j ≠ 0

/-- The residual of the preconditioner row `m` against the identity row `k`: entry `j` of
`m ᵥ* A - e k`. Placed in row `k` of `M`, it is the deviation of row `k` of `M * A`. -/
def residualRow (A : Matrix ι ι ℝ) (m : ι → ℝ) (k j : ι) : ℝ :=
  ∑ i, m i * A i j - if j = k then 1 else 0

/-- Squared Euclidean length of the residual of preconditioner row `m` against row `k`. -/
def residualNormSq (A : Matrix ι ι ℝ) (m : ι → ℝ) (k : ι) : ℝ :=
  ∑ j, (residualRow A m k j) ^ 2

/-- The entries in which the residual of preconditioner row `m` against row `k` is nonzero. -/
def residualSupport (A : Matrix ι ι ℝ) (m : ι → ℝ) (k : ι) : Finset ι :=
  Finset.univ.filter fun j => residualRow A m k j ≠ 0

/-- Row `k` of the left-preconditioned matrix deviates from the identity row exactly by the
residual of preconditioner row `k`. -/
theorem rowDeviation_mulVec_left (M A : Matrix ι ι ℝ) (k j : ι) :
    rowDeviation (M * A) k j = residualRow A (M k) k j := by
  simp [rowDeviation, residualRow, Matrix.mul_apply]

/-! ### Eq. (11): least squares over a sparsity pattern -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The preconditioner row carried by a sparsity pattern `p`: entry `i` collects the
coefficients that `p` maps to `i`. -/
def extendPattern (p : κ → ι) (c : κ → ℝ) (i : ι) : ℝ := ∑ a, if p a = i then c a else 0

/-- The Gram matrix of the rows of `A` selected by the pattern. -/
def patternGram (A : Matrix ι ι ℝ) (p : κ → ι) : Matrix κ κ ℝ :=
  Matrix.of fun a b => ∑ l, A (p a) l * A (p b) l

/-- The entries of the selected rows in column `k`: the right-hand side of the normal
equations of the fit to the identity row `k`. -/
def patternRhs (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (a : κ) : ℝ := A (p a) k

/-- The normal-equation solution over the pattern, defined when the Gram matrix is
invertible. -/
def patternCoefficients (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) : κ → ℝ :=
  (patternGram A p)⁻¹ *ᵥ patternRhs A k p

omit [DecidableEq κ] in
/-- The residual of an extended pattern is the linear combination of the selected rows
minus the identity row. -/
theorem residualRow_extendPattern (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c : κ → ℝ) (j : ι) :
    residualRow A (extendPattern p c) k j = ∑ a, c a * A (p a) j - if j = k then 1 else 0 := by
  show ((∑ i, (∑ a, if p a = i then c a else 0) * A i j) - if j = k then 1 else 0) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ a, ∑ i, (if p a = i then c a else 0) * A i j = c a * A (p a) j := by
    intro a
    have h' : ∀ i, (if p a = i then c a else 0) * A i j = if p a = i then c a * A i j else 0 := by
      intro i
      by_cases hi : p a = i <;> simp [hi]
    simp only [h', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The entries of the Gram matrix. -/
theorem patternGram_apply (A : Matrix ι ι ℝ) (p : κ → ι) (a b : κ) :
    patternGram A p a b = ∑ l, A (p a) l * A (p b) l := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- A row of the Gram matrix applied to the coefficients. -/
theorem patternGram_mulVec_apply (A : Matrix ι ι ℝ) (p : κ → ι) (c : κ → ℝ) (a : κ) :
    (patternGram A p *ᵥ c) a = ∑ b, patternGram A p a b * c b := rfl

omit [DecidableEq ι] in
/-- The Gram matrix is symmetric. -/
theorem patternGram_comm (κ : Type*) (A : Matrix ι ι ℝ) (p : κ → ι) (a b : κ) :
    patternGram A p a b = patternGram A p b a := by
  simp only [patternGram_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq ι] in
/-- The Gram matrix equals its transpose. -/
theorem patternGram_transpose (κ : Type*) (A : Matrix ι ι ℝ) (p : κ → ι) :
    (patternGram A p)ᵀ = patternGram A p := by
  ext a b
  exact patternGram_comm κ A p b a

omit [DecidableEq ι] in
/-- The inverse of the Gram matrix produces a solution of the normal equations. -/
theorem pattern_normal_equations (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι)
    (h : IsUnit (patternGram A p).det) :
    patternGram A p *ᵥ patternCoefficients A k p = patternRhs A k p := by
  rw [patternCoefficients, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

omit [DecidableEq κ] in
/-- The inner product of the residual with a selected row is the defect of the normal
equations. -/
theorem residualRow_inner_patternRow (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c : κ → ℝ)
    (a : κ) :
    ∑ j, residualRow A (extendPattern p c) k j * A (p a) j
      = (patternGram A p *ᵥ c) a - patternRhs A k p a := by
  have h : ∀ j, (∑ b, c b * A (p b) j - if j = k then 1 else 0) * A (p a) j
      = (∑ b, c b * (A (p b) j * A (p a) j)) - if j = k then A (p a) j else 0 := by
    intro j
    by_cases hj : j = k
    · rw [hj]
      have h1 : (∑ b, c b * A (p b) k - (1 : ℝ)) * A (p a) k
          = (∑ b, c b * (A (p b) k * A (p a) k)) - A (p a) k := by
        rw [sub_mul, Finset.sum_mul, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun b _ => by ring
      simpa using h1
    · simp only [ite_eq_right hj, sub_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∑ j, (∑ b, c b * A (p b) j - if j = k then 1 else 0) * A (p a) j
      = (∑ j, ∑ b, c b * (A (p b) j * A (p a) j)) - A (p a) k := by
    rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib]
    simp
  have h2 : ∑ j, ∑ b, c b * (A (p b) j * A (p a) j) = ∑ b, c b * patternGram A p b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      (∑ j, c b * (A (p b) j * A (p a) j))
          = c b * ∑ j, (A (p b) j * A (p a) j) := by rw [Finset.mul_sum]
      _ = _ := rfl
  simp only [residualRow_extendPattern, h1, h2, Matrix.mulVec, dotProduct, patternRhs]
  have hfin : ∀ b, c b * patternGram A p b a = patternGram A p a b * c b := by
    intro b
    rw [patternGram_comm κ]
    ring
  rw [Finset.sum_congr rfl fun b _ => hfin b]

omit [DecidableEq κ] in
/-- A solution of the normal equations is orthogonal to every difference of pattern rows. -/
theorem normal_equations_cross_term (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c c' : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) :
    ∑ j, residualRow A (extendPattern p c) k j *
        (residualRow A (extendPattern p c') k j - residualRow A (extendPattern p c) k j) = 0 := by
  have hdiff : ∀ j, residualRow A (extendPattern p c') k j - residualRow A (extendPattern p c) k j
      = ∑ a, (c' a - c a) * A (p a) j := by
    intro j
    simp only [residualRow_extendPattern]
    rw [show (∑ a, c' a * A (p a) j - if j = k then 1 else 0) -
        (∑ a, c a * A (p a) j - if j = k then 1 else 0)
        = (∑ a, c' a * A (p a) j) - (∑ a, c a * A (p a) j) by ring]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  calc
    _ = ∑ j, ∑ a, residualRow A (extendPattern p c) k j * ((c' a - c a) * A (p a) j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hdiff j, Finset.mul_sum]
    _ = ∑ a, ∑ j, residualRow A (extendPattern p c) k j * ((c' a - c a) * A (p a) j) :=
        Finset.sum_comm
    _ = ∑ a, (c' a - c a) * ∑ j, residualRow A (extendPattern p c) k j * A (p a) j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a, (c' a - c a) * ((patternGram A p *ᵥ c - patternRhs A k p) a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [residualRow_inner_patternRow, Pi.sub_apply]
    _ = 0 := by rw [hc, sub_self]; simp

omit [DecidableEq κ] in
/-- The excess of any other pattern coefficient over a solution of the normal equations is
exactly the squared length of the difference of the two residual rows. -/
theorem residualNormSq_excess (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c c' : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) :
    residualNormSq A (extendPattern p c') k = residualNormSq A (extendPattern p c) k +
      ∑ j, (residualRow A (extendPattern p c') k j - residualRow A (extendPattern p c) k j) ^ 2 := by
  have hcross := normal_equations_cross_term A k p c c' hc
  have h : ∀ j, (residualRow A (extendPattern p c') k j) ^ 2
      = (residualRow A (extendPattern p c) k j) ^ 2
        + 2 * (residualRow A (extendPattern p c) k j *
          (residualRow A (extendPattern p c') k j - residualRow A (extendPattern p c) k j))
        + (residualRow A (extendPattern p c') k j - residualRow A (extendPattern p c) k j) ^ 2 := by
    intro j
    ring
  simp only [residualNormSq, h, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero,
    add_zero]

omit [DecidableEq κ] in
/-- A solution of the normal equations minimizes the squared residual over the pattern. -/
theorem normal_equations_minimizes (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) (c' : κ → ℝ) :
    residualNormSq A (extendPattern p c) k ≤ residualNormSq A (extendPattern p c') k := by
  have hex := residualNormSq_excess A k p c c' hc
  have hn : 0 ≤ ∑ j, (residualRow A (extendPattern p c') k j -
      residualRow A (extendPattern p c) k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

omit [DecidableEq κ] in
/-- Two solutions of the normal equations have the same residual row. -/
theorem normal_equations_residualRow_eq (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c c' : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) (hc' : patternGram A p *ᵥ c' = patternRhs A k p) :
    residualRow A (extendPattern p c') k = residualRow A (extendPattern p c) k := by
  have h1 := residualNormSq_excess A k p c c' hc
  have h2 := residualNormSq_excess A k p c' c hc'
  have hn1 : 0 ≤ ∑ j, (residualRow A (extendPattern p c') k j -
      residualRow A (extendPattern p c) k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn2 : 0 ≤ ∑ j, (residualRow A (extendPattern p c) k j -
      residualRow A (extendPattern p c') k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∑ j, (residualRow A (extendPattern p c') k j -
      residualRow A (extendPattern p c) k j) ^ 2 = 0 := by linarith
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
  funext j
  have hj := hsum j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hj)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The quadratic form of a solution of the normal equations on the selected rows equals its
inner product with the right-hand side. -/
theorem quadraticForm_eq (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) :
    ∑ j, (∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j) = ∑ a, c a * A (p a) k := by
  have hterm : ∀ j, (∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j)
      = ∑ a, ∑ b, c a * c b * (A (p a) j * A (p b) j) := by
    intro j
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hs (a : κ) : ∑ j, ∑ b, c a * c b * (A (p a) j * A (p b) j)
      = ∑ b, c a * (patternGram A p a b * c b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hpt : ∀ j, c a * c b * (A (p a) j * A (p b) j)
        = c a * ((A (p a) j * A (p b) j) * c b) := fun j => by ring
    calc
      (∑ j, c a * c b * (A (p a) j * A (p b) j))
          = ∑ j, c a * ((A (p a) j * A (p b) j) * c b) :=
              Finset.sum_congr rfl fun j _ => hpt j
      _ = c a * ∑ j, (A (p a) j * A (p b) j) * c b := by rw [Finset.mul_sum]
      _ = c a * ((∑ j, A (p a) j * A (p b) j) * c b) := by rw [Finset.sum_mul]
      _ = _ := rfl
  calc
    _ = ∑ j, ∑ a, ∑ b, c a * c b * (A (p a) j * A (p b) j) :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑ a, ∑ j, ∑ b, c a * c b * (A (p a) j * A (p b) j) := Finset.sum_comm
    _ = ∑ a, ∑ b, c a * (patternGram A p a b * c b) := Finset.sum_congr rfl fun a _ => hs a
    _ = ∑ a, c a * ((patternGram A p *ᵥ c) a) := by
        simp only [patternGram_apply, patternGram_mulVec_apply, ← Finset.mul_sum]
    _ = ∑ a, c a * (patternRhs A k p a) := by rw [hc]
    _ = _ := rfl

omit [DecidableEq κ] in
/-- The squared residual of a solution of the normal equations is one minus its inner product
with the right-hand side. -/
theorem normal_equations_residualNormSq (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι) (c : κ → ℝ)
    (hc : patternGram A p *ᵥ c = patternRhs A k p) :
    residualNormSq A (extendPattern p c) k = 1 - ∑ a, c a * A (p a) k := by
  have h : ∀ j, (residualRow A (extendPattern p c) k j) ^ 2
      = (∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j)
        - 2 * (if j = k then ∑ a, c a * A (p a) j else 0) + if j = k then 1 else 0 := by
    intro j
    rw [residualRow_extendPattern]
    by_cases hj : j = k <;> simp [hj] <;> ring
  have h1 : ∑ j, (∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j)
      = ∑ a, c a * A (p a) k := quadraticForm_eq A k p c hc
  rw [residualNormSq]
  calc
    (∑ j, (residualRow A (extendPattern p c) k j) ^ 2)
        = ∑ j, ((∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j)
            - 2 * (if j = k then ∑ a, c a * A (p a) j else 0) + if j = k then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => h j
    _ = (∑ j, (∑ a, c a * A (p a) j) * (∑ b, c b * A (p b) j))
        - ∑ j, 2 * (if j = k then ∑ a, c a * A (p a) j else 0)
        + ∑ j, if j = k then 1 else 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [h1]; simp; ring

/-- The normal-equation solution given by the inverse of the Gram matrix minimizes the squared
residual over the pattern. -/
theorem patternCoefficients_minimizes (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι)
    (h : IsUnit (patternGram A p).det) (c' : κ → ℝ) :
    residualNormSq A (extendPattern p (patternCoefficients A k p)) k ≤
      residualNormSq A (extendPattern p c') k :=
  normal_equations_minimizes A k p _ (pattern_normal_equations A k p h) c'

/-- The squared residual of the normal-equation solution given by the inverse of the Gram
matrix is one minus its inner product with the right-hand side, hence at most one. -/
theorem patternCoefficients_residualNormSq (A : Matrix ι ι ℝ) (k : ι) (p : κ → ι)
    (h : IsUnit (patternGram A p).det) :
    residualNormSq A (extendPattern p (patternCoefficients A k p)) k =
      1 - ∑ a, (patternCoefficients A k p) a * A (p a) k :=
  normal_equations_residualNormSq A k p _ (pattern_normal_equations A k p h)

omit [DecidableEq ι] in
/-- The singleton pattern at `i`: the closed-form diagonal coefficient solves the normal
equations whenever row `i` of `A` is nonzero. -/
theorem diagonal_normal_equations (A : Matrix ι ι ℝ) (i : ι) (p : Unit → ι)
    (hp : p = fun _ => i) (h : ∑ l, (A i l) ^ 2 ≠ 0) :
    patternGram A p *ᵥ (fun _ => A i i / ∑ l, (A i l) ^ 2) = patternRhs A i p := by
  subst hp
  have h1 : (patternGram A (fun _ => i) *ᵥ (fun _ => A i i / ∑ l, (A i l) ^ 2)) ()
      = (∑ l, A i l * A i l) * (A i i / ∑ l, (A i l) ^ 2) := by
    simp [Matrix.mulVec, dotProduct, patternGram]
  have h2 : patternRhs A i (fun _ => i) () = A i i := rfl
  have h3 : ∑ l, A i l * A i l = ∑ l, (A i l) ^ 2 :=
    Finset.sum_congr rfl fun l _ => (sq _).symm
  funext a
  cases a
  rw [h1, h2, h3]
  field_simp

/-- Over the singleton pattern at `i`, the normal-equation solution has the closed-form
diagonal residual `A i i / ∑ l (A i l)^2` times row `i` minus the identity row. -/
theorem diagonal_residualRow (A : Matrix ι ι ℝ) (i : ι) (p : Unit → ι) (hp : p = fun _ => i)
    (h : IsUnit (patternGram A p).det) (hrow : ∑ l, (A i l) ^ 2 ≠ 0) (j : ι) :
    residualRow A (extendPattern p (patternCoefficients A i p)) i j =
      (A i i / ∑ l, (A i l) ^ 2) * A i j - if j = i then 1 else 0 := by
  have heq := normal_equations_residualRow_eq A i p _ _ (pattern_normal_equations A i p h)
    (diagonal_normal_equations A i p hp hrow)
  rw [show residualRow A (extendPattern p (patternCoefficients A i p)) i j
      = residualRow A (extendPattern p (fun _ => A i i / ∑ l, (A i l) ^ 2)) i j from
    (congrFun heq j).symm]
  simp only [residualRow_extendPattern, hp]
  simp

/-! ### Eq. (10): the Frobenius norm of the defect -/

/-- Squared Frobenius norm of a real square matrix. -/
def frobeniusSq (B : Matrix ι ι ℝ) : ℝ := ∑ k, ∑ j, (B k j) ^ 2

/-- The squared Frobenius norm of `M A - 1` is the sum of the squared residuals of the
preconditioner rows. -/
theorem frobeniusSq_preconditioned (M A : Matrix ι ι ℝ) :
    frobeniusSq (M * A - 1) = ∑ k, residualNormSq A (M k) k := by
  simp [frobeniusSq, residualNormSq, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    residualRow, eq_comm]

/-- The residual operator `1 - M A` contracts by the Frobenius radius: the squared Euclidean
length of its image of a vector is at most the squared Frobenius norm of `M A - 1` times the
squared length of the vector. This is a plain Cauchy–Schwarz bound and needs no symmetry. -/
theorem frobenius_contraction (M A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ i, ((1 - M * A) *ᵥ v) i ^ 2 ≤ frobeniusSq (M * A - 1) * ∑ i, v i ^ 2 := by
  have hrow (i : ι) : ((1 - M * A) *ᵥ v) i ^ 2
      ≤ (∑ j, ((M * A - 1) i j) ^ 2) * ∑ j, v j ^ 2 := by
    have hi : ((1 - M * A) *ᵥ v) i = -∑ j, ((M * A - 1) i j) * v j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hi, neg_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (M * A - 1) i j) v
  calc
    _ ≤ ∑ i, (∑ j, ((M * A - 1) i j) ^ 2) * ∑ j, v j ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-! ### Eq. (12): the spectrum of the preconditioned matrix -/

/-- Every complex eigenvalue of a real matrix lies within `√d ε` of `1` when each row deviates
from its identity row by at most `ε` in Euclidean length and in at most `d` entries. -/
theorem eigenvalue_disc {B : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hev : ∀ i, ∑ l, ((B i l : ℝ) : ℂ) * v l = μ * v i)
    (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ k, rowDeviationSq B k ≤ ε ^ 2)
    (hcard : ∀ k, (rowDeviationSupport B k).card ≤ d) :
    ‖μ - 1‖ ≤ Real.sqrt d * ε := by
  classical
  have hne : Nonempty ι := by
    rw [← not_isEmpty_iff]
    intro he
    exact hv (funext fun i => he.elim i)
  obtain ⟨j, -, hjmax⟩ :=
    @Finset.exists_max_image ℝ ι _ Finset.univ (fun i => ‖v i‖)
      (@Finset.univ_nonempty ι _ hne)
  have hjpos : 0 < ‖v j‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv
    funext i
    have hi := hjmax i (Finset.mem_univ i)
    rw [h0] at hi
    simpa using norm_eq_zero.mp (by simpa using hi)
  have heq : (∑ i, ((B j i : ℝ) : ℂ) * v i) = μ * v j := hev j
  have hdev : (μ - 1) * v j = ∑ i, ((rowDeviation B j i : ℝ) : ℂ) * v i := by
    have hvj : v j = ∑ i, (if j = i then v i else 0) := by simp
    rw [sub_mul, one_mul, ← heq, hvj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((B j i : ℝ) : ℂ) * v i - (if j = i then v i else 0)
      = ((B j i - if i = j then 1 else 0 : ℝ) : ℂ) * v i
    by_cases h : j = i
    · subst h
      simp only [ite_true]
      push_cast
      ring
    · have h' : ¬ (i : ι) = j := fun hc => h hc.symm
      rw [ite_eq_right h, ite_eq_right h']
      simp
  have h1 : ∑ i, ‖((rowDeviation B j i : ℝ) : ℂ) * v i‖
      = ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| * ‖v i‖ := by
    have e1 : ∑ i ∈ rowDeviationSupport B j, ‖((rowDeviation B j i : ℝ) : ℂ) * v i‖
        = ∑ i, ‖((rowDeviation B j i : ℝ) : ℂ) * v i‖ :=
      Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => by
        have h0 : rowDeviation B j i = 0 := by
          by_contra h
          exact hi (by simp [rowDeviationSupport, h])
        rw [h0]
        simp)
    rw [← e1]
    exact Finset.sum_congr rfl fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| * ‖v i‖
      ≤ ‖v j‖ * ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hjmax i (Finset.mem_univ i)) (abs_nonneg _)
  have hcs : (∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i|) ^ 2
      ≤ (rowDeviationSupport B j).card * rowDeviationSq B j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (rowDeviationSupport B j)
      (fun i => |rowDeviation B j i|) (fun _ => (1 : ℝ))
    have hcard : ∑ i ∈ rowDeviationSupport B j, (1 : ℝ) ^ 2
        = (rowDeviationSupport B j).card := by simp
    have hone : ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| * (1 : ℝ)
        = ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| := by simp
    have habs : ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| ^ 2 = rowDeviationSq B j := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => sq_abs _) ?_
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      have h0 : rowDeviation B j i = 0 := by
        by_contra h
        exact hi (by simp [rowDeviationSupport, h])
      rw [h0]
      simp
    rw [hcard, hone, habs] at h
    exact h.trans (mul_comm _ _).le
  have hbound : (∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i|) ^ 2 ≤ (d : ℝ) * ε ^ 2 :=
    hcs.trans (mul_le_mul (Nat.cast_le.mpr (hcard j)) (hrow j)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d))
  have h3 : ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| ≤ Real.sqrt d * ε := by
    have hs : Real.sqrt d * ε = Real.sqrt ((d : ℝ) * ε ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε]
    rw [hs]
    exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg ε))).mpr hbound
  have hfinal : ‖(μ - 1) * v j‖ ≤ ‖v j‖ * (Real.sqrt d * ε) := by
    calc
      ‖(μ - 1) * v j‖ = ‖∑ i, ((rowDeviation B j i : ℝ) : ℂ) * v i‖ := by rw [hdev]
      _ ≤ ∑ i, ‖((rowDeviation B j i : ℝ) : ℂ) * v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| * ‖v i‖ := h1
      _ ≤ ‖v j‖ * ∑ i ∈ rowDeviationSupport B j, |rowDeviation B j i| := h2
      _ ≤ ‖v j‖ * (Real.sqrt d * ε) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [norm_mul] at hfinal
  exact le_of_mul_le_mul_right (hfinal.trans_eq (mul_comm _ _)) hjpos

/-- The disc bound of Eq. (12) for the preconditioned matrix: every complex eigenvalue of
`M A` lies within `√d ε` of `1` when the residuals of the preconditioner rows have length at
most `ε` and at most `d` nonzero entries. -/
theorem preconditioned_eigenvalue_disc (M A : Matrix ι ι ℝ) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hev : ∀ i, ∑ l, (((M * A) i l : ℝ) : ℂ) * v l = μ * v i)
    (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ k, residualNormSq A (M k) k ≤ ε ^ 2)
    (hcard : ∀ k, (residualSupport A (M k) k).card ≤ d) :
    ‖μ - 1‖ ≤ Real.sqrt d * ε :=
  eigenvalue_disc hv hev d ε hε hrow hcard

/-- The real form of the disc: a real eigenvalue with a real eigenvector lies in the interval. -/
theorem real_eigenvalue_band {B : Matrix ι ι ℝ} {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (hev : B *ᵥ v = μ • v)
    (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ k, rowDeviationSq B k ≤ ε ^ 2)
    (hcard : ∀ k, (rowDeviationSupport B k).card ≤ d) :
    |μ - 1| ≤ Real.sqrt d * ε := by
  have hv' : (fun i => (v i : ℂ)) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact Complex.ofReal_injective (congrFun h i)
  have hev' : ∀ i, (∑ l, ((B i l : ℝ) : ℂ) * (v l : ℂ)) = ((μ : ℝ) : ℂ) * (v i : ℂ) := by
    intro i
    have h : (∑ l, B i l * v l) = μ * v i := congrFun hev i
    calc
      (∑ l, ((B i l : ℝ) : ℂ) * (v l : ℂ))
          = ∑ l, ((B i l * v l : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun l _ => (Complex.ofReal_mul _ _).symm
      _ = ((∑ l, B i l * v l : ℝ) : ℂ) := by simp only [Complex.ofReal_sum]
      _ = ((μ * v i : ℝ) : ℂ) := by rw [h]
      _ = _ := Complex.ofReal_mul _ _
  have h := eigenvalue_disc hv' hev' d ε hε hrow hcard
  rw [show ((μ : ℝ) : ℂ) - (1 : ℂ) = ((μ - 1 : ℝ) : ℂ) by
    rw [Complex.ofReal_sub, Complex.ofReal_one], Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-! ### Symmetric preconditioned matrices -/

/-- Every entry of the Hermitian eigenvalue list of a real symmetric matrix has a real
eigenvector. -/
theorem eigenvalues_hasEigenvector {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (i : ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ B *ᵥ v = hB.eigenvalues i • v := by
  have hmem : hB.eigenvalues i ∈ spectrum ℝ B := hB.eigenvalues_mem_spectrum_real i
  rw [← Matrix.spectrum_toLin'] at hmem
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem).exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  exact Module.End.mem_eigenspace_iff.mp hv.1

/-- If all eigenvalues of a symmetric matrix lie within `0 ≤ ρ < 1` of `1`,
they are positive and their maximum-to-minimum ratio is at most `(1 + ρ) / (1 - ρ)`. -/
theorem symmetric_condition_number {B : Matrix ι ι ℝ} (hB : B.IsHermitian) [Nonempty ι] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hband : ∀ i : ι, |hB.eigenvalues i - 1| ≤ ρ) :
    Finset.sup' Finset.univ Finset.univ_nonempty hB.eigenvalues /
      Finset.inf' Finset.univ Finset.univ_nonempty hB.eigenvalues ≤ (1 + ρ) / (1 - ρ) := by
  have hlo : 1 - ρ ≤ Finset.inf' Finset.univ Finset.univ_nonempty hB.eigenvalues :=
    Finset.le_inf' _ _ fun i _ => by have h := hband i; rw [abs_le] at h; linarith
  have hhi : Finset.sup' Finset.univ Finset.univ_nonempty hB.eigenvalues ≤ 1 + ρ :=
    Finset.sup'_le _ _ fun i _ => by have h := hband i; rw [abs_le] at h; linarith
  have hpos : 0 < Finset.inf' Finset.univ Finset.univ_nonempty hB.eigenvalues := by linarith
  exact Qatlib.Papers.PrecondQLSA13.MainResults.TotalCostShape.eigenBandKappa _ _ _ _
    (by linarith) (by linarith) hlo hhi hpos

/-- Eq. (12) bounds the spectral condition number of a symmetric preconditioned matrix
by `(1 + √d ε) / (1 - √d ε)` when `√d ε < 1` and each residual row has
squared length at most `ε^2` and at most `d` nonzero entries. -/
theorem preconditioned_condition_number (M A : Matrix ι ι ℝ) [Nonempty ι]
    (hMA : (M * A).IsHermitian) (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ k, residualNormSq A (M k) k ≤ ε ^ 2)
    (hcard : ∀ k, (residualSupport A (M k) k).card ≤ d)
    (hlt : Real.sqrt d * ε < 1) :
    Finset.sup' Finset.univ Finset.univ_nonempty hMA.eigenvalues /
      Finset.inf' Finset.univ Finset.univ_nonempty hMA.eigenvalues
      ≤ (1 + Real.sqrt d * ε) / (1 - Real.sqrt d * ε) := by
  refine symmetric_condition_number hMA _ (mul_nonneg (Real.sqrt_nonneg _) hε) hlt ?_
  intro i
  obtain ⟨v, hv, hev⟩ := eigenvalues_hasEigenvector hMA i
  have hrow' : ∀ k, rowDeviationSq (M * A) k ≤ ε ^ 2 := hrow
  have hcard' : ∀ k, (rowDeviationSupport (M * A) k).card ≤ d := hcard
  exact real_eigenvalue_band hv hev d ε hε hrow' hcard'

open scoped Matrix.Norms.L2Operator in
/-- A real symmetric matrix whose real eigenvalues are all at most `ρ` in absolute value
applies to every vector with factor `ρ`: the operator norm of a symmetric matrix is its
spectral radius, here read off from the Rayleigh quotient. -/
theorem symmetric_contraction {S : Matrix ι ι ℝ} (hS : S.IsSymm) {ρ : ℝ}
    (hband : ∀ (mu : ℝ) (v : ι → ℝ), v ≠ 0 → S *ᵥ v = mu • v → |mu| ≤ ρ) (v : ι → ℝ) :
    ∑ i, (S *ᵥ v) i ^ 2 ≤ ρ ^ 2 * ∑ i, v i ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with he | hne
  · simp
  · have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
    have hLin : (Matrix.toEuclideanLin S).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have hTsym : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).IsSymmetric := hLin
    have hTapply : ∀ x : EuclideanSpace ℝ ι,
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S) x
          = WithLp.toLp 2 (S *ᵥ x.ofLp) := by
      intro x
      have h1 : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S) x
          = Matrix.toEuclideanLin S x := rfl
      rw [h1, Matrix.toLpLin_apply]
    have hband' : ∀ (x : EuclideanSpace ℝ ι) (mu : ℝ), x ≠ 0 →
        Matrix.toEuclideanLin S x = mu • x → |mu| ≤ ρ := by
      intro x mu hx h
      have hx' : x.ofLp ≠ 0 := by
        intro h0
        apply hx
        have h1 : WithLp.toLp 2 (x.ofLp : ι → ℝ) = x := WithLp.toLp_ofLp 2 x
        rw [h0, WithLp.toLp_zero] at h1
        exact h1.symm
      refine hband mu x.ofLp hx' ?_
      have h2 := congrArg WithLp.ofLp h
      rw [Matrix.toLpLin_apply] at h2
      simpa using h2
    obtain ⟨xMax, hxMax⟩ := hLin.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
    obtain ⟨xMin, hxMin⟩ := hLin.hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
    have hcoe : (fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
              (x : EuclideanSpace ℝ ι))
        = (fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
            RCLike.re (inner ℝ (Matrix.toEuclideanLin S (x : EuclideanSpace ℝ ι))
              (x : EuclideanSpace ℝ ι)) / ‖(x : EuclideanSpace ℝ ι)‖ ^ 2) := by
      funext x
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      rfl
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hxMax hxMin
    rw [← hcoe] at hxMax hxMin
    have hbandMax := hband' _ _ hxMax.2 (Module.End.mem_eigenspace_iff.mp hxMax.1)
    have hbandMin := hband' _ _ hxMin.2 (Module.End.mem_eigenspace_iff.mp hxMin.1)
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans hbandMax
    have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
          (x : EuclideanSpace ℝ ι)) :=
      ⟨‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖, by
        rintro _ ⟨y, rfl⟩
        exact le_trans (le_abs_self _)
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient_le_norm _)⟩
    have hbdd' : BddBelow (Set.range fun x : {x : EuclideanSpace ℝ ι // x ≠ 0} =>
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
          (x : EuclideanSpace ℝ ι)) :=
      ⟨-‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖, by
        rintro _ ⟨y, rfl⟩
        exact le_trans (neg_le_neg
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient_le_norm _))
          (neg_abs_le _)⟩
    have hlo : ∀ x : EuclideanSpace ℝ ι,
        -ρ ≤ (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousLinearMap.rayleighQuotient_apply_zero]
        simpa using hρ
      · have h1 : (⨅ y : {y : EuclideanSpace ℝ ι // y ≠ 0},
              (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
                (y : EuclideanSpace ℝ ι))
            ≤ (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient x :=
          ciInf_le hbdd' (⟨x, hx⟩ : {x : EuclideanSpace ℝ ι // x ≠ 0})
        linarith [neg_abs_le (⨅ y : {y : EuclideanSpace ℝ ι // y ≠ 0},
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
            (y : EuclideanSpace ℝ ι))]
    have hhi : ∀ x : EuclideanSpace ℝ ι,
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient x ≤ ρ := by
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousLinearMap.rayleighQuotient_apply_zero]
        simpa using hρ
      · have h1 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient x
            ≤ ⨆ y : {y : EuclideanSpace ℝ ι // y ≠ 0},
              (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
                (y : EuclideanSpace ℝ ι) :=
          le_ciSup hbdd (⟨x, hx⟩ : {x : EuclideanSpace ℝ ι // x ≠ 0})
        linarith [le_abs_self (⨆ y : {y : EuclideanSpace ℝ ι // y ≠ 0},
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).rayleighQuotient
            (y : EuclideanSpace ℝ ι))]
    have hnormS : ‖S‖ ≤ ρ := by
      rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
        ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hTsym]
      refine ciSup_le fun x => ?_
      rw [abs_le]
      exact ⟨hlo x, hhi x⟩
    have hsq : ∀ w : ι → ℝ,
        ∑ i, w i ^ 2 = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ ^ 2 := by
      intro w
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hstep : ‖(WithLp.toLp 2 (S *ᵥ v) : EuclideanSpace ℝ ι)‖
        ≤ ρ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
      have h1 := Matrix.l2_opNorm_mulVec S (WithLp.toLp 2 v)
      have h2 : (EuclideanSpace.equiv ι ℝ).symm (S *ᵥ (WithLp.toLp 2 v : EuclideanSpace ℝ ι).ofLp)
          = WithLp.toLp 2 (S *ᵥ v) := by
        rw [WithLp.ofLp_toLp]
        rfl
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hnormS (norm_nonneg _))
    have h5 := hsq (S *ᵥ v)
    rw [h5, hsq v]
    exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mpr hstep).trans_eq
      (mul_pow ρ _ 2)

/-- The residual operator `1 - M A` of a symmetric preconditioned matrix contracts every
vector by the disc radius `√d ε`. -/
theorem preconditioned_contraction (M A : Matrix ι ι ℝ) (hMA : (M * A).IsSymm) (d : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hrow : ∀ k, residualNormSq A (M k) k ≤ ε ^ 2)
    (hcard : ∀ k, (residualSupport A (M k) k).card ≤ d)
    (v : ι → ℝ) :
    ∑ i, ((1 - M * A) *ᵥ v) i ^ 2 ≤ (Real.sqrt d * ε) ^ 2 * ∑ i, v i ^ 2 := by
  have hS : (1 - M * A).IsSymm := Matrix.isSymm_one.sub hMA
  refine symmetric_contraction hS ?_ v
  intro mu w hw hev
  have hMAw : (M * A) *ᵥ w = (1 - mu) • w := by
    have h : w - (M * A) *ᵥ w = mu • w := by
      simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using hev
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hrow' : ∀ k, rowDeviationSq (M * A) k ≤ ε ^ 2 := hrow
  have hcard' : ∀ k, (rowDeviationSupport (M * A) k).card ≤ d := hcard
  have hband := real_eigenvalue_band hw hMAw d ε hε hrow' hcard'
  rw [show (1 - mu : ℝ) - 1 = -mu by ring, abs_neg] at hband
  exact hband

end Qatlib.Papers.PrecondQLSA13.MainResults.SparsityBand
