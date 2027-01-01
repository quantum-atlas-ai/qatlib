/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.PhaseRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A square root of each qubit unitary with its arithmetic cost

For `W ∈ SU(2)` the shifted matrix `1 + W` is a scalar times a unitary,
unless `W = -1`. Scaling this shift gives a square root of `W`. Use the
phase extraction step twice to cover `U(2)`, including repeated spectra.
This is the root needed in the multiqubit control decomposition for
the gate count in arXiv:1901.07653v3, Eq. (36).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

namespace Qubit

variable {U V : Matrix Bool Bool ℂ}

open scoped ComplexOrder

/-- The inner product of either shifted column with itself. -/
def shiftSize (W : Matrix Bool Bool ℂ) : ℝ := 2 * (1 + (W false false).re)

private theorem shift_gram (hU : U ∈ unitaryGroup Bool ℂ) (hd : U.det = 1) :
    (1 + U)ᴴ * (1 + U) = shiftSize U • (1 : Matrix Bool Bool ℂ) := by
  obtain ⟨ht,hf⟩ := bool_unitary_det_one hU hd
  rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, show Uᴴ * U = 1 from hU.1]
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [conjTranspose_apply, ht, hf, Matrix.smul_apply, shiftSize] <;> ring

private theorem shift_square (hU : U ∈ unitaryGroup Bool ℂ) (hd : U.det = 1) :
    (1 + U) * (1 + U) = shiftSize U • U := by
  have he : U * (1 + U)ᴴ = 1 + U := by
    rw [conjTranspose_add, conjTranspose_one, Matrix.mul_add, Matrix.mul_one,
      show U * Uᴴ = 1 from hU.2, add_comm]
  conv => lhs; lhs; rw [← he]
  rw [Matrix.mul_assoc, shift_gram hU hd, Matrix.mul_smul, Matrix.mul_one]

/-- Compute the shifted size, test zero, then take the inverse square
root and scale the eight real components of the sum. The exceptional
case returns a fixed scalar matrix. -/
def specialRoot (W : Matrix Bool Bool ℂ) : Run (Matrix Bool Bool ℂ) :=
  let t := shiftSize W
  if t = 0 then ⟨Complex.I • 1, 3⟩ else
    ⟨(Real.sqrt t)⁻¹ • (1+W), 3+2+8+8⟩

theorem specialRoot_work (W : Matrix Bool Bool ℂ) : (specialRoot W).work ≤ 21 := by
  dsimp only [specialRoot]
  split <;> norm_num

/-- Explicit formula whenever the shift is nonzero. -/
theorem specialRoot_nonzero (h : shiftSize U ≠ 0) :
    (specialRoot U).value = (Real.sqrt (shiftSize U))⁻¹ • (1+U) := by
  dsimp only [specialRoot]
  rw [ite_eq_right h]

/-- A unitary square root for arbitrary determinant-one input. -/
theorem specialRoot_spec (hU : U ∈ unitaryGroup Bool ℂ) (hd : U.det = 1) :
    (specialRoot U).value ∈ unitaryGroup Bool ℂ ∧
      (specialRoot U).value * (specialRoot U).value = U := by
  have hg := shift_gram hU hd
  by_cases h : shiftSize U = 0
  · rw [h, zero_smul] at hg
    have hu : U = -1 := by
      exact eq_neg_of_add_eq_zero_right (Matrix.conjTranspose_mul_self_eq_zero.mp hg)
    dsimp only [specialRoot]
    rw [ite_eq_left h]
    refine ⟨smul_mem_unitaryGroup Complex.norm_I (unitaryGroup Bool ℂ).one_mem, ?_⟩
    change (Complex.I • (1 : Matrix Bool Bool ℂ)) * (Complex.I • 1) = U
    rw [smul_mul_smul, Matrix.one_mul, ← sq, Complex.I_sq, hu, neg_one_smul]
  have hp : 0 ≤ shiftSize U := by
    have hh := (posSemidef_conjTranspose_mul_self (1+U)).diag_nonneg (i := false)
    rw [hg, Matrix.smul_apply, Matrix.one_apply_eq] at hh
    simpa [Complex.real_smul] using hh
  have hv : (Real.sqrt (shiftSize U))⁻¹ * (Real.sqrt (shiftSize U))⁻¹ * shiftSize U = 1 := by
    rw [← mul_inv, ← sq, Real.sq_sqrt hp, inv_mul_cancel₀ h]
  rw [specialRoot_nonzero h]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_smul,
      star_trivial, smul_mul_smul, hg, smul_smul, hv, one_smul]
  · rw [smul_mul_smul, shift_square hU hd, smul_smul, hv, one_smul]

/-- A selected root of any qubit unitary. Four complex products put
back the selected scalar root. -/
def root (U : Matrix Bool Bool ℂ) : Run (Matrix Bool Bool ℂ) :=
  (splitPhase U).bind fun p => (phaseRoot p.1).bind fun z =>
    (specialRoot p.2).bind fun V => ⟨z • V, 4*6⟩

theorem root_work (U : Matrix Bool Bool ℂ) : (root U).work ≤ 96 := by
  dsimp only [root, Run.bind]
  have hs := splitPhase_work U
  have hw := phaseRoot_work (splitPhase U).value.1
  have hv := specialRoot_work (splitPhase U).value.2
  omega

/-- No choice of eigenbasis or phase angles is needed. -/
theorem root_spec (hU : U ∈ unitaryGroup Bool ℂ) :
    (root U).value ∈ unitaryGroup Bool ℂ ∧ (root U).value * (root U).value = U := by
  obtain ⟨hw,hW,hd,he⟩ := splitPhase_spec hU
  have hu : star (splitPhase U).value.1 * (splitPhase U).value.1 = 1 := by
    change (starRingEnd ℂ) _ * _ = 1
    rw [Complex.conj_mul', hw]
    norm_num
  obtain ⟨hz,hz'⟩ := phaseRoot_spec hu
  obtain ⟨hV,hV'⟩ := specialRoot_spec hW hd
  dsimp only [root, Run.bind]
  refine ⟨smul_mem_unitaryGroup hz hV, ?_⟩
  rw [smul_mul_smul, ← sq, hz', hV', he]

end Qubit

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
