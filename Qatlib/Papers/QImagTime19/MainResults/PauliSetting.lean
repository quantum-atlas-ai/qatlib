/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SparseFit

/-!
# Pauli settings for a sparse QITE fit

A setting specifies one single-qubit basis on each site. Different
compatible Pauli words can use the same full bit-string distribution.
This makes precise one cost convention in the discussion on p. 2 of
arXiv:1901.07653v3. The statements use probabilities, not empirical
averages at finite sample size.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliSetting

open Matrix hiding hadamard
open PauliWords SparseFit
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The measurement basis has the Pauli eigenvectors as columns.
At an unused site the computational basis is sufficient. -/
def axis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => hadamard
  | 2 => phaseS * hadamard
  | 3 => 1

/-- Each of the four basis choices is unitary. -/
theorem axis_unitary (a : Fin 4) : axis a ∈ unitaryGroup (Fin 2) ℂ := by
  have hp : phaseS ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phaseS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases a
  · exact (unitaryGroup _ _).one_mem
  · exact hadamard_unitary
  · exact (unitaryGroup _ _).mul_mem hp hadamard_unitary
  · exact (unitaryGroup _ _).one_mem

/-- Multiplication sign assigned to a measured bit. -/
def score (w : Fin 4) (b : Fin 2) : ℂ := if w = 0 ∨ b = 0 then 1 else -1

private theorem local_entry {a w : Fin 4} (h : w = 0 ∨ w = a) (x y : Fin 2) :
    (pauliMatrix w * axis a) x y = axis a x y * score w y := by
  rcases h with h|rfl
  · simp [h, pauliMatrix, score]
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    norm_num [pauliMatrix, pauliX, pauliY, pauliZ, phaseS, hadamard, walsh, axis,
      Matrix.mul_apply, Matrix.one_apply, score, Fin.sum_univ_two] <;>
    simp [← mul_assoc]

variable {d : ℕ}

/-- One tensor-product basis reads a word if they agree at all nonidentity sites. -/
def Reads (a w : Word d) : Prop := ∀ i, w i = 0 ∨ w i = a i

/-- The product basis corresponding to a setting. -/
def axes (a : Word d) : Matrix (Basis d) (Basis d) ℂ :=
  of fun x y => ∏ i, axis (a i) (x i) (y i)

/-- Multiply the recorded signs, ignoring all identity sites. -/
def result (w : Word d) (y : Basis d) : ℂ := ∏ i, score (w i) (y i)

/-- The simultaneous basis change is unitary on the entire domain. -/
theorem unitary (a : Word d) : axes a ∈ unitaryGroup (Basis d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext x y
  have h (i : Fin d) : axis (a i) * (axis (a i))ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (axis_unitary _)
  calc
    _ = ∏ i, (axis (a i) * (axis (a i))ᴴ) (x i) (y i) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        axes, Matrix.of_apply, star_prod, Finset.prod_mul_distrib, Fintype.prod_sum]
    _ = _ := by
      simp only [h, Matrix.one_apply]
      by_cases he : x = y
      · subst y
        simp
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
        rw [ite_eq_right he]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A single basis diagonalizes every compatible word with these outcome scores. -/
theorem diagonalize {a w : Word d} (h : Reads a w) :
    op w * axes a = axes a * diagonal (result w) := by
  ext x y
  calc
    _ = ∏ i, (pauliMatrix (w i) * axis (a i)) (x i) (y i) := by
      simp only [Matrix.mul_apply, op, axes, Matrix.of_apply,
        Finset.prod_mul_distrib, Fintype.prod_sum]
    _ = _ := by
      rw [Matrix.mul_diagonal]
      simp only [local_entry (h _), axes, Matrix.of_apply, result, Finset.prod_mul_distrib]

/-- The full bit-string probability under the chosen setting. -/
def probability (a : Word d) (ψ : State (Basis d)) (y : Basis d) : ℝ :=
  ‖amp (act (axes a)ᴴ ψ) y‖ ^ 2

/-- These Born weights are a probability law for a normalized input. -/
theorem law (a : Word d) {ψ : State (Basis d)} (hψ : ‖ψ‖ = 1) :
    (∀ y, 0 ≤ probability a ψ y) ∧ ∑ y, probability a ψ y = 1 := by
  have h : (axes a)ᴴ ∈ unitaryGroup (Basis d) ℂ := Unitary.star_mem (unitary a)
  refine ⟨fun _ => sq_nonneg _,?_⟩
  have he := (norm_act_unitary h ψ).trans hψ
  rw [← one_pow 2, ← he, EuclideanSpace.norm_sq_eq]
  rfl

/-- The same bit-string law gives each compatible Pauli expectation. -/
theorem readout {a w : Word d} (h : Reads a w) (ψ : State (Basis d)) :
    value ψ w = ∑ y, result w y * (probability a ψ y : ℂ) := by
  let φ := act (axes a)ᴴ ψ
  have hu : axes a * (axes a)ᴴ = 1 := Unitary.mul_star_self_of_mem (unitary a)
  have hx : act (axes a) φ = ψ := by rw [show φ = act (axes a)ᴴ ψ from rfl, ← act_mul, hu, act_one]
  have hv : act (op w) ψ = act (axes a) (act (diagonal (result w)) φ) := by
    rw [← act_mul, ← diagonalize h, act_mul, hx]
  rw [value, hv, ← Matrix.conjTranspose_conjTranspose (axes a), ← FilterIdentity.move]
  change inner ℂ φ (act (diagonal (result w)) φ) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (diagonal (result w) *ᵥ φ.ofLp) y * star (amp φ y) =
    result w y * ((‖amp φ y‖ ^ 2 : ℝ) : ℂ)
  rw [Matrix.mulVec_diagonal, mul_assoc, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rfl

end Qatlib.Papers.QImagTime19.MainResults.PauliSetting
