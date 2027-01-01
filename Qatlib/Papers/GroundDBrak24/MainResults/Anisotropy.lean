/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.BondEdges
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spin symmetry of the XXZ example

Section XI of [GroundDBrak24] calls the model of Eq. (30) with
anisotropy one half SU(2) symmetric. The same special unitary on
each site fails to commute with the full Hamiltonian. We compare
one matrix entry after summing over all bonds, so no independence
or absence of cancellations between adjacent bonds is assumed.

[Fixed source, p. 22](https://arxiv.org/pdf/2408.03987v2#page=22).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.Anisotropy

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliYBool)
open BondEdges BondMatrices BondEmbedding SegmentProgram

variable {n m : ℕ}

/-- Apply the same one-site matrix on every spin. -/
def collective (n : ℕ) (U : Qubit) : RegOp n :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

/-- The phase factor makes the one-site Hadamard special unitary. -/
def rotation : Qubit := Complex.I • Hadamard

private theorem scale_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    z • U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  simp

/-- A witness in the actual single-spin special unitary group. -/
theorem rotation_special : rotation ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨scale_unitary hadamard_unitary Complex.I Complex.norm_I, ?_⟩
  rw [rotation, Matrix.det_smul, Fintype.card_bool, Complex.I_sq,
    ← Matrix.det_submatrix_equiv_self boolEquivFin2.symm, Matrix.det_fin_two]
  change (-1 : ℂ) * (Hadamard false false * Hadamard true true -
    Hadamard false true * Hadamard true false) = 1
  simp [Hadamard]
  ring_nf
  norm_num [sqrt2_sq]

private theorem as_hadamard (n : ℕ) :
    collective n rotation = Complex.I ^ n • HadamardN n := by
  ext x y
  simp [collective, rotation, HadamardN, Finset.prod_mul_distrib]

/-- The collective rotation acts unitarily on the whole register. -/
theorem collective_unitary (n : ℕ) :
    collective n rotation ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rw [as_hadamard]
  exact scale_unitary (hadamardN_unitary n) _ (by simp)

private def value (n : ℕ) : ℂ := Complex.I ^ n * ((Real.sqrt 2 : ℂ)⁻¹) ^ n

private theorem value_ne (n : ℕ) : value n ≠ 0 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold value
  exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (inv_ne_zero h))

private theorem uniform_column (x : Reg n) :
    collective n rotation x (ZeroStr n) = value n := by
  rw [as_hadamard, Matrix.smul_apply, hadamardN_apply_zero_right]
  rfl

private theorem zero_column (e : Edge n) (y : Reg n) :
    e.term (1/2) y (ZeroStr n) = if y = ZeroStr n then (1 : ℂ)/2 else 0 := by
  have h : (∀ i, i ≠ e.a → i ≠ e.b → y i = false) ∧
      (y e.a = false ∧ y e.b = false) ↔ y = ZeroStr n := by
    constructor
    · rintro ⟨h',ha,hb⟩
      funext i
      by_cases hi : i = e.a
      · exact hi.symm ▸ ha
      by_cases hj : i = e.b
      · exact hj.symm ▸ hb
      exact h' i hi hj
    · rintro rfl
      exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  rw [Edge.term, pair_entry]
  simp only [← h, ite_and]
  change (if ∀ i, i ≠ e.a → i ≠ e.b → y i = false then
    xxz (1/2) (y e.a, y e.b) (false, false) else 0) = _
  congr 1
  cases y e.a <;> cases y e.b <;>
    norm_num [xxz, PauliX, PauliZ, permMatrix, pauliYBool, Complex.I_mul_I]

private def row (e : Edge n) (x : Reg n) : ℝ :=
  if x e.a = x e.b then 1/2 else 3/2

private theorem row_sum (e : Edge n) (x : Reg n) :
    (∑ y, e.term (1/2) x y) = (row e x : ℂ) := by
  let d := splitPair e.distinct
  let f (y : (Bool × Bool) × Spectators e.a e.b) :=
    xxz (1/2) (x e.a, x e.b) y.1 * (1 : Matrix _ _ ℂ) (d x).2 y.2
  change (∑ y, f (d y)) = _
  rw [Equiv.sum_comp d f, Fintype.sum_prod_type]
  simp only [f, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  unfold row
  cases x e.a <;> cases x e.b <;>
    norm_num [xxz, Fintype.sum_prod_type, PauliX, PauliZ, permMatrix, pauliYBool, Complex.I_mul_I]

private theorem left_entry (e : Edge n) (x : Reg n) :
    (e.term (1/2) * collective n rotation) x (ZeroStr n) = (row e x : ℂ) * value n := by
  simp only [Matrix.mul_apply, uniform_column, ← Finset.sum_mul, row_sum]

private theorem right_entry (e : Edge n) (x : Reg n) :
    (collective n rotation * e.term (1/2)) x (ZeroStr n) = ((1/2 : ℝ) : ℂ) * value n := by
  simp only [Matrix.mul_apply, zero_column, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, uniform_column]
  push_cast
  ring

/-- On every nonempty family of bonds, the global rotation fails to commute
with the complete XXZ sum at anisotropy one half. -/
theorem noncommuting (E : Fin m → Edge n) (hm : 0 < m) :
    ¬ Commute (hamiltonian E (1/2)) (collective n rotation) := by
  let i : Fin m := ⟨0, hm⟩
  let x : Reg n := fun a => decide (a = (E i).a)
  have hlt : (∑ _ : Fin m, (1/2 : ℝ)) < ∑ j, row (E j) x := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · unfold row
      split <;> norm_num
    · simp [row, x, (E i).distinct.symm]
      norm_num
  intro h
  have he := congrArg (fun A : RegOp n => A x (ZeroStr n)) h.eq
  simp only [hamiltonian, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply,
    left_entry, right_entry] at he
  rw [← Finset.sum_mul, ← Finset.sum_mul] at he
  have hs := mul_right_cancel₀ (value_ne n) he
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ofReal_inj] at hs
  exact hlt.ne hs.symm

/-- The periodic model of Eq. (30), including the ten-site example, fails
invariance under the simultaneous action of all single-site SU(2) rotations. -/
theorem ring_counterexample (hn : 2 ≤ n) :
    ∃ U ∈ Matrix.specialUnitaryGroup Bool ℂ,
      collective n U ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
        ¬ Commute (hamiltonian (ringEdge hn) (1/2)) (collective n U) :=
  ⟨rotation, rotation_special, collective_unitary n, noncommuting _ (by omega)⟩

end Qatlib.Papers.GroundDBrak24.MainResults.Anisotropy
