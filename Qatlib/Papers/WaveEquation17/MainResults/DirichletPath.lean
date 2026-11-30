/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic

@[expose] public section

/-!
# Discrete Dirichlet wave evolution

Sections 2–3 of arXiv:1711.05394v4 use a signed incidence matrix with
endpoint columns to realize Dirichlet conditions. For the path we construct
those columns explicitly, prove the centered stencil, and differentiate the
exact matrix exponential to recover the discrete wave evolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.WaveEquation17.MainResults.DirichletPath

/-- Site and edge register of the Dirichlet path with `n` dynamical sites. -/
abbrev WaveIndex (n : ℕ) := Fin n ⊕ Fin (n + 1)

/-- The row of a signed path incidence matrix includes its left and right edges.
The extreme columns represent the two Dirichlet boundary contributions. -/
def incidence (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
  fun i e => (if e = i.castSucc then ((a⁻¹ : ℝ) : ℂ) else 0) -
    (if e = i.succ then ((a⁻¹ : ℝ) : ℂ) else 0)

/-- The negative centered second difference with zero exterior values. -/
def laplacian (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    (if i = j then 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2 else 0) -
      (if i.val + 1 = j.val then ((a⁻¹ : ℝ) : ℂ) ^ 2 else 0) -
      (if j.val + 1 = i.val then ((a⁻¹ : ℝ) : ℂ) ^ 2 else 0)

private theorem incidence_conj (n : ℕ) (a : ℝ) (i : Fin n) (e : Fin (n + 1)) :
    star (incidence n a i e) = incidence n a i e := by
  simp only [incidence, star_sub]
  congr 1 <;> split <;> simp

/-- The signed incidence Gram matrix gives the actual Dirichlet stencil, including the
two endpoint contributions when there is only one dynamical site. -/
theorem incidence_gram (n : ℕ) (a : ℝ) :
    incidence n a * (incidence n a)ᴴ = laplacian n a := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  simp_rw [incidence_conj]
  simp only [incidence, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Fin.castSucc_inj, Fin.succ_inj]
  have hl : (j.succ = i.castSucc) ↔ j.val + 1 = i.val := by
    simp [Fin.ext_iff]
  have hr : (j.castSucc = i.succ) ↔ i.val + 1 = j.val := by
    simp [Fin.ext_iff, eq_comm]
  simp only [hl, hr, laplacian]
  by_cases hij : i = j
  · subst j
    simp; ring
  · by_cases h₁ : i.val + 1 = j.val <;> by_cases h₂ : j.val + 1 = i.val <;>
      simp [hij, Ne.symm hij, h₁, h₂] <;> ring

/-- The exact number of basis states in the site-edge register. -/
theorem index_card (n : ℕ) : Fintype.card (WaveIndex n) = 2 * n + 1 := by
  simp [WaveIndex, two_mul, add_assoc]

/-- The block Hamiltonian of the discrete wave encoding. -/
def hamiltonian (n : ℕ) (a : ℝ) : Matrix (WaveIndex n) (WaveIndex n) ℂ :=
  Matrix.fromBlocks 0 (incidence n a) (incidence n a)ᴴ 0

/-- The incidence block and its adjoint make the wave Hamiltonian Hermitian. -/
theorem hamiltonian_hermitian (n : ℕ) (a : ℝ) : (hamiltonian n a).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  simp [Matrix.fromBlocks_conjTranspose]

/-- An incidence row vanishes off its two incident edge positions. -/
theorem incidence_eq_zero_of_not_incident (n : ℕ) (a : ℝ) (i : Fin n) (e : Fin (n + 1))
    (hl : e ≠ i.castSucc) (hr : e ≠ i.succ) : incidence n a i e = 0 := by
  simp [incidence, hl, hr]

/-- The exact discrete evolution operator for real time. -/
def propagator (n : ℕ) (a t : ℝ) : Matrix (WaveIndex n) (WaveIndex n) ℂ :=
  NormedSpace.exp (t • ((-Complex.I) • hamiltonian n a))

/-- At time zero the evolution is the identity. -/
theorem propagator_zero (n : ℕ) (a : ℝ) : propagator n a 0 = 1 := by
  simp [propagator]

/-- The actual finite exponential satisfies the first-order Schrödinger equation. -/
theorem propagator_hasDerivAt (n : ℕ) (a t : ℝ) :
    HasDerivAt (propagator n a) (((-Complex.I) • hamiltonian n a) * propagator n a t) t :=
  hasDerivAt_exp_smul_const' ((-Complex.I) • hamiltonian n a) t

/-- In the site block, the generator squared acts by the negative Dirichlet Laplacian. -/
theorem propagator_second_derivative (n : ℕ) (a t : ℝ) :
    HasDerivAt (fun s => deriv (propagator n a) s)
      (-(Matrix.fromBlocks (laplacian n a) 0 0 ((incidence n a)ᴴ * incidence n a)) *
        propagator n a t) t := by
  let G : Matrix (WaveIndex n) (WaveIndex n) ℂ := (-Complex.I) • hamiltonian n a
  have hd : HasDerivAt (fun s => G * propagator n a s)
      (G * (G * propagator n a t)) t :=
    (propagator_hasDerivAt n a t).const_mul G
  have hderiv : (fun s => deriv (propagator n a) s) = (fun s => G * propagator n a s) :=
    funext (fun s => (propagator_hasDerivAt n a s).deriv)
  have hsq : G * G =
      -Matrix.fromBlocks (laplacian n a) 0 0 ((incidence n a)ᴴ * incidence n a) := by
    dsimp only [G]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
      neg_one_smul, hamiltonian, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, incidence_gram]
  rw [hderiv]
  simpa only [← Matrix.mul_assoc, hsq] using hd

end Qatlib.Papers.WaveEquation17.MainResults.DirichletPath
