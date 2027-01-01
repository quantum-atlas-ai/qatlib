/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliPairs
public import Qatlib.Papers.QImagTime19.MainResults.PauliReduction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Pure witnesses for the two-site Pauli expectation table

For each real nonidentity Pauli P on two sites we purify (I ± P)/4
using two more sites. Both inputs have real amplitudes and all their
two-site Pauli expectations agree except the one for P. The construction
tests the information required in Eq. (11) of [QImagTime19]. It imposes
no restriction on how the reduced state was prepared.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliWitness

open Matrix PauliWords PauliProducts PauliPairs PauliReduction
open LocalSupport FilterIdentity RegisterAlignment

/-- Two sites being measured and two untouched purifying sites. -/
abbrev Register := Basis 2 × Basis 2

/-- The two signs in the pair of test states. -/
def polarity (b : Bool) : ℂ := if b then 1 else -1

/-- Twice the projector onto the chosen eigenspace. -/
def numerator (w : Word 2) (b : Bool) : Matrix (Basis 2) (Basis 2) ℂ :=
  1 + polarity b • op w

/-- An explicit purification with real amplitudes for a real word. -/
def input (w : Word 2) (b : Bool) : State Register :=
  state (Equiv.refl _) ((Real.sqrt (1/8) : ℂ) • numerator w b)

/-- Measure the indicated Pauli on the first two sites alone. -/
def observable (w : Word 2) : Matrix Register Register ℂ :=
  exterior (Equiv.refl _) (op w)

/-- The full expectation, before extracting a real part. -/
def value (w : Word 2) (ψ : State Register) : ℂ :=
  inner ℂ ψ (act (observable w) ψ)

private theorem numerator_hermitian (w : Word 2) (b : Bool) :
    (numerator w b)ᴴ = numerator w b := by
  have h : star (polarity b) = polarity b := by cases b <;> simp [polarity]
  rw [numerator, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, h, (PauliWords.hermitian w).eq]

private theorem numerator_square (w : Word 2) (b : Bool) :
    numerator w b * numerator w b = numerator w b + numerator w b := by
  have h : polarity b * polarity b = 1 := by cases b <;> simp [polarity]
  simp only [numerator, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, h, one_smul, square]
  abel

/-- The traced state really is (I ± P)/4. -/
theorem marginal_input (w : Word 2) (b : Bool) :
    FilterIdentity.marginal (Equiv.refl _) (input w b) =
      (1/4:ℂ) • numerator w b := by
  have hs : (Real.sqrt (1/8) : ℂ) * star (Real.sqrt (1/8) : ℂ) = 1/8 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt
      (by norm_num : (0:ℝ) ≤ 1/8)]
    norm_num
  rw [FilterIdentity.marginal, input, amplitude_state, reduced,
    Matrix.conjTranspose_smul, numerator_hermitian, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hs, numerator_square, smul_add, ← add_smul]
  norm_num

/-- Both test states are normalized whenever the Pauli is nontrivial. -/
theorem normalized {w : Word 2} (hw : w ∈ targets) (b : Bool) :
    ‖input w b‖ = 1 := by
  have hn : w ≠ 0 := fun h =>
    Finset.mem_compl.mp hw (h ▸ Finset.mem_insert_self _ _)
  have ht : (FilterIdentity.marginal (Equiv.refl _) (input w b)).trace = 1 := by
    rw [marginal_input, numerator, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      traceless hn, Matrix.trace_one]
    norm_num [Basis]
  rw [FilterIdentity.marginal, reduced, Matrix.trace_mul_comm, ← inner_trace,
    inner_self_eq_norm_sq_to_K] at ht
  have h : ‖input w b‖ ^ 2 = 1 := by
    have hc := congrArg Complex.re ht
    simpa [← Complex.ofReal_pow] using hc
  nlinarith [norm_nonneg (input w b)]

/-- The purifications of the real observables have real computational amplitudes. -/
theorem real_input {w : Word 2} (hw : w ∈ targets) (b : Bool) :
    RealState (input w b) := by
  have hn : w ∉ active 2 := fun h =>
    Finset.mem_compl.mp hw (Finset.mem_insert_of_mem h)
  rintro ⟨x,y⟩
  have hz : star (op w x y) = op w x y := by simp only [op_star, ite_eq_right hn, one_mul]
  have hp : star (polarity b) = polarity b := by cases b <;> simp [polarity]
  change star ((Real.sqrt (1/8) : ℂ) * ((1 : Matrix (Basis 2) (Basis 2) ℂ) x y +
    polarity b * op w x y)) = _
  rw [star_mul, star_add, star_mul, hz, hp, mul_comm (op w x y), mul_comm _ (star (Real.sqrt _ : ℂ))]
  change _ = (Real.sqrt (1/8) : ℂ) * ((1 : Matrix (Basis 2) (Basis 2) ℂ) x y + polarity b * op w x y)
  by_cases h : x = y <;> simp [Matrix.one_apply, h]

/-- The identity reads one. A nonidentity expectation vanishes unless
it is precisely the selected word, in which case it reads the selected sign. -/
theorem readout (q w : Word 2) (b : Bool) :
    value q (input w b) = (if q = 0 then 1 else 0) + if q = w then polarity b else 0 := by
  have ht : (op q).trace = if q = 0 then (4:ℂ) else 0 := by
    have h := pairing q 0
    norm_num [zero_word] at h
    exact h
  rw [value, observable, ← FilterIdentity.test, marginal_input, numerator, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, ht, pairing]
  split_ifs <;> norm_num <;> ring

end Qatlib.Papers.QImagTime19.MainResults.PauliWitness
