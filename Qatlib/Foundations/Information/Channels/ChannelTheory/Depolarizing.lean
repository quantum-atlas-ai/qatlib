/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polymorphic discrete depolarizing and bit-flip channels (`Q = 0`)

Provides a zero-`Qatlib`-import, Mathlib-native discrete depolarizing channel on arbitrary
finite-dimensional matrices `Matrix V V ℂ`, together with a clean algebraic single-qubit
bit-flip map supporting both flip-probability (`p`) and keep-probability (`1 - p`) conventions.

## Main statements

* `depolarizing_trace`: trace preservation for every nonempty finite basis `V`.
* `depolarizing_projector_overlap`: exact pure-state fidelity `p + (1 - p) / d`.
* `depolarizing_compose`: semigroup law on trace-one operators.
* `bitFlip_apply`, `bitFlip_trace`, `bitFlip_keep_complement`: algebraic single-qubit
  bit-flip laws and convention bridge.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.ChannelTheory.Depolarizing

open Matrix
open scoped Matrix

/-- Polymorphic discrete depolarizing channel mixing `ρ` with weight `p` and the maximally
mixed state `I / d` with weight `1 - p`. -/
noncomputable def depolarizing {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℂ) (ρ : Matrix V V ℂ) : Matrix V V ℂ :=
  p • ρ + ((1 - p) / (Fintype.card V : ℂ)) • (1 : Matrix V V ℂ)

/-- At `p = 1`, the depolarizing channel is the identity map. -/
@[simp] theorem depolarizing_one {V : Type*} [Fintype V] [DecidableEq V] (ρ : Matrix V V ℂ) :
    depolarizing 1 ρ = ρ := by
  simp [depolarizing]

/-- At `p = 0`, the depolarizing channel outputs the maximally mixed matrix `I / d`. -/
@[simp] theorem depolarizing_zero {V : Type*} [Fintype V] [DecidableEq V] (ρ : Matrix V V ℂ) :
    depolarizing 0 ρ = ((Fintype.card V : ℂ)⁻¹) • (1 : Matrix V V ℂ) := by
  simp [depolarizing, one_div]

/-- On a trace-one matrix over a nonempty finite basis, the depolarizing channel preserves
unit trace. -/
theorem depolarizing_trace_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : ℂ) (ρ : Matrix V V ℂ) (hρ : ρ.trace = 1) :
    (depolarizing p ρ).trace = 1 := by
  have hd : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [depolarizing, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, hρ, mul_one]
  field_simp [hd]
  ring

/-- Composing two depolarizing channels on a trace-one operator multiplies their retention
parameters. -/
theorem depolarizing_compose {V : Type*} [Fintype V] [DecidableEq V]
    (p q : ℂ) (ρ : Matrix V V ℂ) :
    depolarizing p (depolarizing q ρ) = depolarizing (p * q) ρ := by
  simp only [depolarizing, smul_add, smul_smul, add_assoc]
  congr 1
  rw [← add_smul]
  congr 1
  ring

/-- Pure-state fidelity of the depolarizing channel: for any trace-one idempotent projector
`P`, the trace overlap `Tr(D_p(P) P)` equals `p + (1 - p) / |V|`. -/
theorem depolarizing_projector_overlap {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hidem : P * P = P) (htrace : P.trace = 1) (p : ℂ) :
    (depolarizing p P * P).trace = p + (1 - p) / (Fintype.card V : ℂ) := by
  rw [depolarizing, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hidem, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrace]
  simp

/-- Single-qubit bit-flip mixture parameterized by flip probability `p`. -/
def bitFlip (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * ρ * !![0, 1; 1, 0])

/-- Single-qubit bit-flip mixture parameterized by keep (no-flip) probability `q`. -/
def bitFlipKeep (q : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bitFlip (1 - q) ρ

/-- Convention bridge between flip-probability and keep-probability parametrizations. -/
@[simp] theorem bitFlipKeep_one_sub (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bitFlipKeep (1 - p) ρ = bitFlip p ρ := by
  simp [bitFlipKeep]

/-- Entrywise action of the single-qubit bit-flip mixture. -/
theorem bitFlip_apply (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    bitFlip p ρ i j = (1 - (p : ℂ)) * ρ i j + (p : ℂ) * ρ (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [bitFlip, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_one] <;>
    simp

/-- The single-qubit bit-flip mixture preserves trace for every real parameter `p`. -/
@[simp] theorem bitFlip_trace (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bitFlip p ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, bitFlip_apply]
  have h0 : (1 : Fin 2) - 0 = 1 := by decide
  have h1 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h0, h1]
  ring

/-- Action of the bit-flip mixture on the computational basis state `|0⟩⟨0|`. -/
theorem bitFlip_basis_zero (p : ℝ) :
    bitFlip p (Matrix.diagonal ![1, 0]) =
      Matrix.diagonal ![1 - (p : ℂ), (p : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bitFlip_apply, Matrix.diagonal]

end Qatlib.Foundations.ChannelTheory.Depolarizing
