/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean energy of finite block-tridiagonal matrices

The block sizes may vary with degree. The Loewner estimate uses the Hermitian
sum of each diagonal block and Euclidean operator norms of the two maps across
each edge. Young's inequality allocates half the edge norm budget to each end.
-/

@[expose] public section

open Matrix WithLp
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Qatlib.Concepts.CarlemanODE.DissipLift

universe u

/-- Basis indices of `N` consecutive blocks starting at index `k`. -/
abbrev BlockIndex (B : ℕ → Type u) (k : ℕ) : ℕ → Type u
  | 0 => PEmpty
  | N + 1 => B k ⊕ BlockIndex B (k + 1) N

instance {B : ℕ → Type*} [∀ k, Fintype (B k)] (k N : ℕ) : Fintype (BlockIndex B k N) :=
  match N with
  | 0 => inferInstanceAs (Fintype PEmpty)
  | n + 1 =>
    letI := instFintypeBlockIndex (B := B) (k + 1) n
    inferInstanceAs (Fintype (B k ⊕ BlockIndex B (k + 1) n))

instance {B : ℕ → Type*} [∀ k, DecidableEq (B k)] (k N : ℕ) :
    DecidableEq (BlockIndex B k N) :=
  match N with
  | 0 => inferInstanceAs (DecidableEq PEmpty)
  | n + 1 =>
    letI := instDecidableEqBlockIndex (B := B) (k + 1) n
    inferInstanceAs (DecidableEq (B k ⊕ BlockIndex B (k + 1) n))

variable {B : ℕ → Type*}

/-- Block-tridiagonal matrix. The upper and lower maps indexed by `k` join
blocks `k` and `k + 1`; both are omitted at the final boundary. -/
def blockTridiagonal
    (D : ∀ k, Matrix (B k) (B k) ℂ) (U : ∀ k, Matrix (B k) (B (k + 1)) ℂ)
    (L : ∀ k, Matrix (B (k + 1)) (B k) ℂ) :
    (k N : ℕ) → Matrix (BlockIndex B k N) (BlockIndex B k N) ℂ
  | _, 0 => 0
  | k, 1 => Matrix.fromBlocks (D k) 0 0 0
  | k, n + 2 =>
    Matrix.fromBlocks (D k)
      (Matrix.of fun i => Sum.elim (U k i) (fun _ => 0))
      (Matrix.of fun i j => Sum.elim (fun a => L k a j) (fun _ => 0) i)
      (blockTridiagonal D U L (k + 1) (n + 1))

section Forms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Real part of the standard Euclidean pairing with a matrix action. -/
private def energy (A : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ y)).re

/-- Squared Euclidean norm in the coordinate basis. -/
private noncomputable def mass (x : m → ℂ) : ℝ := ‖(toLp 2 x : EuclideanSpace ℂ m)‖ ^ 2

/-- Squared Euclidean norms add across the two summands of a direct sum. -/
private theorem mass_sum (x : m ⊕ n → ℂ) :
    mass x = mass (x ∘ Sum.inl) + mass (x ∘ Sum.inr) := by
  simp [mass, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Function.comp_def]

/-- Taking the adjoint exchanges the two arguments of the real pairing. -/
private theorem energy_adjoint (A : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) :
    energy Aᴴ y x = energy A x y := by
  rw [energy, energy, Matrix.star_dotProduct, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
  rfl

/-- A real scalar identity has energy equal to the scalar times the squared norm. -/
private theorem energy_scalar [DecidableEq m] (c : ℝ) (x : m → ℂ) :
    energy ((c : ℂ) • (1 : Matrix m m ℂ)) x x = c * mass x := by
  rw [energy, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mass, norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

/-- A Loewner bound for a Hermitian sum is equivalent to the corresponding real energy bound. -/
private theorem add_adjoint_le_iff_energy [DecidableEq m] (A : Matrix m m ℂ) (c : ℝ) :
    A + Aᴴ ≤ (c : ℂ) • 1 ↔ ∀ x, 2 * energy A x x ≤ c * mass x := by
  have hh : ((c : ℂ) • (1 : Matrix m m ℂ) - (A + Aᴴ)).IsHermitian := by
    simp [Matrix.IsHermitian, add_comm]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hh]
  apply forall_congr'
  intro x
  have hr : (star x ⬝ᵥ
      (((c : ℂ) • (1 : Matrix m m ℂ) - (A + Aᴴ)) *ᵥ x)).re =
        c * mass x - 2 * energy A x x := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Complex.sub_re, Complex.add_re]
    change energy ((c : ℂ) • (1 : Matrix m m ℂ)) x x -
      (energy A x x + energy Aᴴ x x) = _
    rw [energy_scalar, energy_adjoint]
    ring
  have hi : 0 = (star x ⬝ᵥ
      (((c : ℂ) • (1 : Matrix m m ℂ) - (A + Aᴴ)) *ᵥ x)).im := by
    have h := congrArg Complex.im (hh.star_dotProduct_mulVec_comm x x)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [Complex.nonneg_iff, hr, and_iff_left hi, sub_nonneg]

/-- A Euclidean operator norm budget bounds the real pairing by half the budget
times the sum of the two squared Euclidean norms. -/
private theorem energy_le_young [DecidableEq n] (A : Matrix m n ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hA : ‖A‖ ≤ r) (x : m → ℂ) (y : n → ℂ) :
    energy A x y ≤ r / 2 * (mass x + mass y) := by
  let u : EuclideanSpace ℂ m := toLp 2 x
  let v : EuclideanSpace ℂ n := toLp 2 y
  let w : EuclideanSpace ℂ m := toLp 2 (A *ᵥ y)
  have hw : ‖w‖ ≤ r * ‖v‖ :=
    (A.l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
  calc
    energy A x y = (inner ℂ u w).re := by
      simp [energy, u, w, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    _ ≤ ‖u‖ * ‖w‖ := re_inner_le_norm (𝕜 := ℂ) u w
    _ ≤ ‖u‖ * (r * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg u)
    _ ≤ r / 2 * (mass x + mass y) := by
      change ‖u‖ * (r * ‖v‖) ≤ r / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
      nlinarith [mul_nonneg hr (sq_nonneg (‖u‖ - ‖v‖))]

/-- The energy of a two-by-two block matrix is the sum of the four block pairings. -/
private theorem energy_from_blocks (D : Matrix m m ℂ) (U : Matrix m n ℂ)
    (L : Matrix n m ℂ) (E : Matrix n n ℂ) (x : m ⊕ n → ℂ) :
    energy (Matrix.fromBlocks D U L E) x x =
      energy D (x ∘ Sum.inl) (x ∘ Sum.inl) + energy E (x ∘ Sum.inr) (x ∘ Sum.inr) +
      energy U (x ∘ Sum.inl) (x ∘ Sum.inr) + energy L (x ∘ Sum.inr) (x ∘ Sum.inl) := by
  simp [energy, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_def,
    mul_add, Finset.sum_add_distrib, Complex.add_re]
  ring

end Forms

variable [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]

/-- The incoming edge contributes `g k / 2` times the energy of the first block.
The outgoing edge is charged to the next block by induction. -/
private theorem tridiagonal_energy
    (D : ∀ k, Matrix (B k) (B k) ℂ) (U : ∀ k, Matrix (B k) (B (k + 1)) ℂ)
    (L : ∀ k, Matrix (B (k + 1)) (B k) ℂ)
    (d u l g : ℕ → ℝ) (c : ℝ)
    (hD : ∀ k, D k + (D k)ᴴ ≤ ((2 * d k : ℝ) : ℂ) • 1)
    (hU : ∀ k, ‖U k‖ ≤ u k) (hL : ∀ k, ‖L k‖ ≤ l k)
    (hg : ∀ k, g (k + 1) = u k + l k)
    (hrow : ∀ k, d k + g k / 2 + g (k + 1) / 2 ≤ c)
    (k n : ℕ) (x : BlockIndex B k (n + 1) → ℂ) :
    energy (blockTridiagonal D U L k (n + 1)) x x +
      g k / 2 * mass (x ∘ Sum.inl) ≤ c * mass x := by
  induction n generalizing k with
  | zero =>
    have hd := (add_adjoint_le_iff_energy _ _).mp (hD k) (x ∘ Sum.inl)
    have hm : 0 ≤ mass (x ∘ Sum.inl) := sq_nonneg _
    have hg' : 0 ≤ g (k + 1) := by
      rw [hg]
      exact add_nonneg ((norm_nonneg _).trans (hU k)) ((norm_nonneg _).trans (hL k))
    have hc := mul_le_mul_of_nonneg_right (hrow k) hm
    have he := mul_nonneg (div_nonneg hg' (by norm_num : (0 : ℝ) ≤ 2)) hm
    rw [blockTridiagonal, energy_from_blocks, mass_sum]
    simp [energy, Matrix.mulVec, dotProduct, mass, EuclideanSpace.norm_sq_eq] at *
    linarith
  | succ n ih =>
    let x₀ : B k → ℂ := x ∘ Sum.inl
    let tail : BlockIndex B (k + 1) (n + 1) → ℂ := x ∘ Sum.inr
    let x₁ : B (k + 1) → ℂ := tail ∘ Sum.inl
    have hd := (add_adjoint_le_iff_energy _ _).mp (hD k) x₀
    have hu := energy_le_young (U k) ((norm_nonneg _).trans (hU k)) (hU k) x₀ x₁
    have hl := energy_le_young (L k) ((norm_nonneg _).trans (hL k)) (hL k) x₁ x₀
    have ht := ih (k + 1) tail
    have hc := mul_le_mul_of_nonneg_right (hrow k) (sq_nonneg (‖(toLp 2 x₀ : EuclideanSpace ℂ _)‖))
    change (d k + g k / 2 + g (k + 1) / 2) * mass x₀ ≤ c * mass x₀ at hc
    rw [blockTridiagonal, energy_from_blocks, mass_sum]
    have hu' : energy (Matrix.of fun i => Sum.elim (U k i) (fun _ => 0)) x₀ tail =
        energy (U k) x₀ x₁ := by
      simp [energy, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁, Function.comp_def]
    have hl' : energy (Matrix.of fun i j => Sum.elim (fun a => L k a j) (fun _ => 0) i) tail x₀ =
        energy (L k) x₁ x₀ := by
      simp [energy, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x₁, Function.comp_def]
    change _ + _ + energy _ x₀ tail + energy _ tail x₀ + g k / 2 * mass x₀ ≤
      c * (mass x₀ + mass tail)
    rw [hu', hl']
    change _ + g (k + 1) / 2 * mass x₁ ≤ c * mass tail at ht
    rw [hg] at hc ht
    nlinarith only [hd, hu, hl, ht, hc]

/-- Block row estimates in Euclidean norm give a Loewner bound on the Hermitian
sum. The initial incoming budget may be zero or any nonnegative overestimate. -/
theorem block_tridiagonal_add_adjoint_le
    (D : ∀ k, Matrix (B k) (B k) ℂ) (U : ∀ k, Matrix (B k) (B (k + 1)) ℂ)
    (L : ∀ k, Matrix (B (k + 1)) (B k) ℂ)
    (d u l g : ℕ → ℝ) (c : ℝ)
    (hD : ∀ k, D k + (D k)ᴴ ≤ ((2 * d k : ℝ) : ℂ) • 1)
    (hU : ∀ k, ‖U k‖ ≤ u k) (hL : ∀ k, ‖L k‖ ≤ l k)
    (hg : ∀ k, g (k + 1) = u k + l k)
    (hrow : ∀ k, d k + g k / 2 + g (k + 1) / 2 ≤ c)
    (N : ℕ) (hg₀ : 0 ≤ g 0) :
    blockTridiagonal D U L 0 (N + 1) + (blockTridiagonal D U L 0 (N + 1))ᴴ ≤
      ((2 * c : ℝ) : ℂ) • 1 := by
  apply (add_adjoint_le_iff_energy _ _).mpr
  intro x
  have h := tridiagonal_energy D U L d u l g c hD hU hL hg hrow 0 N x
  have h₀ : 0 ≤ g 0 / 2 * mass (x ∘ Sum.inl) :=
    mul_nonneg (div_nonneg hg₀ (by norm_num)) (sq_nonneg _)
  nlinarith only [h, h₀]

end Qatlib.Concepts.CarlemanODE.DissipLift
