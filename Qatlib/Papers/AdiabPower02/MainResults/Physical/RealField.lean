/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.GroundColumn
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.FieldCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A real form of the physical driver and every diagonal perturbation

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Crossing

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-- Pauli X on one wire is the adjacency of a single coordinate flip. -/
theorem flip_entry (i : Fin n) (x y : Reg n) :
    wireGate n i PauliX x y = if turn i x = y then 1 else 0 := by
  rw [wireGate_apply]
  have he : turn i x = y ↔ (∀ j : Fin n, j ≠ i → x j = y j) ∧ x i = !(y i) := by
    constructor
    · intro h
      subst y
      simp [turn]
    · rintro ⟨h,h'⟩
      funext j
      by_cases hj : j = i
      · simp [hj, turn, h']
      simp [hj, turn, h j hj]
  simp only [PauliX, permMatrix, Matrix.of_apply, he]
  split_ifs <;> tauto

/-- The Pauli sum is the real hypercube kinetic matrix after complexification. -/
theorem kinetic_eq (n : ℕ) :
    initialHamiltonian (IndependentRegister.cost (n := n)) = liftReal (kinetic n) := by
  rw [Hamming.initial, IndependentRegister.driver_pauli]
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, flip_entry,
    liftReal, Matrix.map_apply, kinetic, hops, Matrix.of_apply, Matrix.one_apply]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ofNat,
    apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Arbitrary diagonal costs have the same affine interpolation in the two conventions. -/
theorem path_eq (f : Reg n → ℝ) (s : ℝ) : Hamming.path f s = liftReal (field f s) := by
  rw [Hamming.path, kinetic_eq]
  ext x y
  simp [field, costHamiltonian, liftReal, Matrix.diagonal_apply]
  split <;> simp

/-- Hermiticity of the original path holds for any real cost function. -/
theorem hermitian (f : Reg n → ℝ) (s : ℝ) : (Hamming.path f s).IsHermitian := by
  rw [path_eq]
  exact lift_hermitian (field_hermitian f s)

/-- The lift preserves both ordered levels and hence the ordered gap. -/
theorem separation (f : Reg n → ℝ) (s : ℝ) :
    Levels.separation (hermitian f s) = upper f s - bottom f s := by
  have h := lift_gap (field_hermitian f s)
  suffices ∀ u : (Hamming.path f s).IsHermitian, Levels.separation u = upper f s - bottom f s from
    this (hermitian f s)
  rw [path_eq]
  intro _
  exact h

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
