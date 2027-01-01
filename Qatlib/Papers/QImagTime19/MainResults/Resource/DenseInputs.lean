/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliStep
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arithmetic from local moments to the normalized fit inputs

Use exact arithmetic including a square root and reciprocal. The
local filter matrix exp(−τH) is supplied, as are the moments and
local Hamiltonian. All other input matrices for the real solve are
assembled here, including the Pauli matrices themselves.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs

open Matrix DenseElimination AssembleFit PauliTable LocalSolver FilterScale

variable {N : ℕ} (T : Finset (Fin N))

/-- The basis-state indexing type on a domain. -/
abbrev Space := T → Bool

/-- Form the Pauli arrays by entrywise products over the q letters.
A factor of a tensor product is looked up as a fixed scalar. -/
def words : Run (Label T → Matrix (Space T) (Space T) ℂ) :=
  tabulate fun w => grid fun x y => ⟨test T w x y, 6*T.card⟩

theorem words_value : (words T).value = test T := by
  funext w
  ext
  rfl

theorem words_work : (words T).work = 4^T.card * (2^T.card * (2^T.card * (6*T.card))) := by
  simp [words,grid,tabulate,Space]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Dense synthesis, usable both for the density matrix and the final
generator. Each matrix entry accumulates a sum of weighted Pauli entries. -/
def combine (P : J → Matrix I I ℂ) (a : J → ℂ) : Run (Matrix I I ℂ) :=
  grid fun x y => accumulate fun w => AssembleFit.mul (a w) (P w x y)

theorem combine_value (P : J → Matrix I I ℂ) (a : J → ℂ) :
    (combine P a).value = ∑ w, a w • P w := by
  ext i j
  rw [Matrix.sum_apply]
  rfl

theorem combine_work (P : J → Matrix I I ℂ) (a : J → ℂ) :
    (combine P a).work = Fintype.card I * (Fintype.card I * (8 * Fintype.card J)) := by
  simp [combine,grid,accumulate,tabulate,Run.bind,AssembleFit.mul]
  left
  ring

/-- Divide the moment table by the local dimension before synthesis. -/
def read (P : Label T → Matrix (Space T) (Space T) ℂ) (a : Label T → ℂ) :=
  (⟨(1/2 : ℂ)^T.card,T.card⟩ : Run ℂ).bind fun c =>
  (tabulate fun w => AssembleFit.mul c (a w)).bind fun z => combine P z

theorem read_value (a : Label T → ℂ) :
    (read T (test T) a).value = reconstruct T a := by
  simp only [read, Run.bind, tabulate, AssembleFit.mul, combine_value, reconstruct]

theorem read_work (P : Label T → Matrix (Space T) (Space T) ℂ) (a : Label T → ℂ) :
    (read T P a).work = T.card + (4^T.card * 6 + 2^T.card * (2^T.card * (8 * 4^T.card))) := by
  simp [read, Run.bind, tabulate, AssembleFit.mul, combine_work, Space]

variable [DecidableEq I]

/-- Supply the finite difference or the first-order local prediction.
For the difference, invert τ once and charge each entry for subtraction
and real scaling. Negating a complex entry costs two real operations. -/
def prediction (rule : FitRule) (H F : Matrix I I ℂ) (τ : ℝ) : Run (Matrix I I ℂ) :=
  match rule with
  | .linear => grid fun x y => ⟨-H x y,2⟩
  | .finite =>
    (⟨τ⁻¹,1⟩ : Run ℝ).bind fun c =>
      grid fun x y => ⟨c • (F x y - (1 : Matrix I I ℂ) x y),4⟩

theorem prediction_value (rule : FitRule) (H : Matrix I I ℂ) (τ : ℝ) :
    (prediction rule H (filterOp H τ) τ).value = rule.input H τ := by
  cases rule <;> ext <;> rfl

theorem prediction_work (rule : FitRule) (H F : Matrix I I ℂ) (τ : ℝ) :
    (prediction rule H F τ).work ≤ 1 + Fintype.card I * (Fintype.card I * 4) := by
  cases rule <;> simp [prediction,grid,Run.bind,tabulate]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide : 2 ≤ 4))).trans (Nat.le_add_left _ _)

omit [DecidableEq I] in
/-- Adjoint, one dense matrix product and a trace pairing followed
by the square root, reciprocal and a real scaling of every entry. -/
def scale (F ρ X : Matrix I I ℂ) : Run (Matrix I I ℂ) :=
  (⟨Fᴴ,Fintype.card I ^ 2⟩ : Run (Matrix I I ℂ)).bind fun D =>
  (product D F).bind fun G =>
  (pair G ρ).bind fun z =>
  (⟨(Real.sqrt z.re)⁻¹,2⟩ : Run ℝ).bind fun c =>
    grid fun i j => ⟨c • X i j,2⟩

theorem scale_value (H ρ X : Matrix I I ℂ) (τ : ℝ) :
    (scale (filterOp H τ) ρ X).value = scaledTarget H τ ρ X := by
  simp only [scale,Run.bind,product_value,pair_value]
  ext
  rfl

omit [DecidableEq I] in
theorem scale_work (F ρ X : Matrix I I ℂ) :
    (scale F ρ X).work =
      8 * Fintype.card I ^ 3 + 11 * Fintype.card I ^ 2 + 2 * Fintype.card I + 2 := by
  simp [scale,Run.bind,product_work,pair_work,grid,tabulate]
  ring

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs
