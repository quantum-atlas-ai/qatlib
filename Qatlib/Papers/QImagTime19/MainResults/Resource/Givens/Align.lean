/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.SpecialRoot

@[expose] public section

/-!
# Aligning a special unitary with the Pauli axes

To select the single-qubit factors of a controlled qubit gate, let `D`
be diagonal with the phase of the upper-right entry of `W ∈ SU(2)`
in position zero. Then `B = W (D X Dᴴ) Z` lies in `SU(2)` with a
nonnegative real upper-left entry. Its shifted square root conjugates
`Z` to `W (D X Dᴴ)`. No trigonometric evaluation is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination
open Qatlib.Foundations.PureStateMath

namespace Qubit

variable {U V : Matrix Bool Bool ℂ}

/-- Phase of a scalar with the value one at zero. Charge three
arithmetic operations, a root, a zero test, and up to two divisions. -/
def direction (z : ℂ) : Run ℂ :=
  (square z).bind fun a =>
    let r := Real.sqrt a
    if r = 0 then ⟨1,2⟩ else ⟨⟨z.re/r,z.im/r⟩,4⟩

theorem direction_work (z : ℂ) : (direction z).work ≤ 7 := by
  dsimp only [direction, square, Run.bind]
  split <;> norm_num

theorem direction_spec (z : ℂ) : ‖(direction z).value‖ = 1 ∧
    z * star (direction z).value = (‖z‖ : ℂ) := by
  have he : Real.sqrt (square z).value = ‖z‖ := (Complex.norm_def z).symm
  dsimp only [direction, Run.bind]
  rw [he]
  by_cases h : ‖z‖ = 0
  · rw [ite_eq_left h]
    simp [norm_eq_zero.mp h]
  rw [ite_eq_right h]
  have hz : (⟨z.re / ‖z‖, z.im / ‖z‖⟩ : ℂ) = z / (‖z‖ : ℂ) := by
    apply Complex.ext <;> simp
  dsimp only
  rw [hz]
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self h]
  · change z * (starRingEnd ℂ) _ = _
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj',
      div_eq_iff (Complex.ofReal_ne_zero.mpr h)]
    ring

/-- Place the computed direction at address zero. -/
def align (W : Matrix Bool Bool ℂ) : Run (Matrix Bool Bool ℂ) :=
  (direction (W false true)).bind fun z => ⟨diagonal fun i => if i then 1 else z, 0⟩

theorem align_unitary (W : Matrix Bool Bool ℂ) : (align W).value ∈ unitaryGroup Bool ℂ := by
  apply diagonal_mem_unitaryGroup
  intro i
  cases i
  · exact (direction_spec (W false true)).1
  · exact norm_one

/-- Taking the adjoint preserves unitarity. -/
theorem adj_unitary (hU : U ∈ unitaryGroup Bool ℂ) : Uᴴ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact hU.2

private theorem aligned_entry (W : Matrix Bool Bool ℂ) :
    (W * ((align W).value * PauliX * (align W).valueᴴ) * PauliZ) false false =
      (‖W false true‖ : ℂ) := by
  simpa [align, Run.bind, PauliX, permMatrix, PauliZ, Matrix.mul_apply, diagonal_apply,
    conjTranspose_apply] using! (direction_spec (W false true)).2

private theorem aligned_det (hd : U.det = 1) (hV : V ∈ unitaryGroup Bool ℂ) :
    (U * (V * PauliX * Vᴴ) * PauliZ).det = 1 := by
  have hX : PauliX.det = -1 := by simp [PauliX, permMatrix, det_apply_bool]
  have hZ : PauliZ.det = -1 := by simp [PauliZ]
  have hp : V.det * Vᴴ.det = 1 := by
    rw [← Matrix.det_mul, show V * Vᴴ = 1 from hV.2, Matrix.det_one]
  simp only [Matrix.det_mul, hd, hX, hZ, mul_neg_one, neg_mul, neg_neg, hp]

private theorem aligned_flip {r : ℝ} (hU : U ∈ unitaryGroup Bool ℂ)
    (hd : U.det = 1) (hr : U false false = (r:ℂ)) : U * PauliZ = PauliZ * Uᴴ := by
  obtain ⟨ht,hf⟩ := bool_unitary_det_one hU hd
  ext i j
  cases i <;> cases j <;>
    simp [PauliZ, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, ht, hf, hr]

/-- Root conjugation for this aligned matrix. The sign at `W₀₁ = 0`
is fixed by `direction`, so even diagonal inputs are covered. -/
theorem align_spec (hU : U ∈ unitaryGroup Bool ℂ) (hd : U.det = 1) :
    let D := (align U).value
    let M := U * (D * PauliX * Dᴴ)
    let T := (specialRoot (M * PauliZ)).value
    T ∈ unitaryGroup Bool ℂ ∧ T * PauliZ * Tᴴ = M := by
  intro D M T
  let B := M * PauliZ
  have hD : D ∈ unitaryGroup Bool ℂ := align_unitary U
  have hB : B ∈ unitaryGroup Bool ℂ := mul_mem_unitaryGroup
    (mul_mem_unitaryGroup hU (mul_mem_unitaryGroup (mul_mem_unitaryGroup hD pauliX_unitary)
      (adj_unitary hD))) pauliZ_unitary
  have hdB : B.det = 1 := aligned_det hd hD
  have hf : B false false = (‖U false true‖ : ℂ) := aligned_entry U
  have hs : shiftSize B ≠ 0 := by
    rw [shiftSize, hf, Complex.ofReal_re]
    exact (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))).ne'
  have hflip : B * PauliZ = PauliZ * Bᴴ := aligned_flip hB hdB hf
  have hT : T * PauliZ = PauliZ * Tᴴ := by
    change (specialRoot B).value * PauliZ = PauliZ * (specialRoot B).valueᴴ
    rw [specialRoot_nonzero hs, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hflip]
  obtain ⟨hu, hsq⟩ := specialRoot_spec hB hdB
  have hsq' : T * T = B := hsq
  refine ⟨hu, ?_⟩
  rw [hT, Matrix.mul_assoc, ← conjTranspose_mul, hsq', ← hflip]
  change M * PauliZ * PauliZ = M
  rw [Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]

end Qubit

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
