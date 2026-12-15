/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A negative diagonal in the swap Gram construction

For [Childs2010], Eq. (27), use the two diagonal energies −1 and 0 and row
bound 1. The third basis label is the padding label. The same construction
appears in Eq. (28.4) of the 2025 lecture notes.
-/

namespace Qatlib.Papers.ContDiscWalk08

open Matrix Complex
open Qatlib.Foundations.PureStateMath

/-- The swap on the two three-label registers, in lexicographic order. -/
def paddingSwap : Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j => if i.val = j.val % 3 * 3 + j.val / 3 then 1 else 0

/-- The two columns of the printed construction at energies −1 and 0.
The principal square root of −1 is `I`, and the zero row uses the padding label. -/
def printedLift : Matrix (Fin 9) (Fin 2) ℂ :=
  !![I, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 1; 0, 0; 0, 0; 0, 0]

/-- The lift after adding the identity to the two-level Hamiltonian.
Both its row bound and its padding convention are the same as before the shift. -/
def shiftedLift : Matrix (Fin 9) (Fin 2) ℂ :=
  !![0, 0; 0, 0; 1, 0; 0, 0; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0]

/-- The intended Hamiltonian for the two-level example. -/
def negativeDiagonal : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-1, 0]

/-- The printed lift preserves norms but returns the wrong sign at the negative energy. -/
theorem printed_lift_gram :
    printedLiftᴴ * printedLift = 1 ∧
    printedLiftᴴ * paddingSwap * printedLift = diagonal ![(1 : ℂ), 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [printedLift, paddingSwap, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.diagonal, Complex.conj_I,
      Complex.I_mul_I]

/-- The printed and intended evolutions send the same normalized equal superposition
to orthogonal states at time π/2. The displayed vectors use a common normalization. -/
theorem printed_gram_half_pi_orthogonal :
    let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    let ψ : Fin 2 → ℂ := ![s, s]
    let t := Real.pi / 2
    let p := HamiltonianEvolution (printedLiftᴴ * paddingSwap * printedLift) t *ᵥ ψ
    let q := HamiltonianEvolution negativeDiagonal t *ᵥ ψ
    p = ![-I * s, s] ∧ q = ![I * s, s] ∧ star p ⬝ᵥ q = 0 := by
  dsimp only
  rw [printed_lift_gram.2]
  have hneg : Complex.exp (-(I * (Real.pi / 2 : ℝ))) = -I := by
    have h : I * (Real.pi / 2 : ℝ) = (Real.pi : ℂ) / 2 * I := by push_cast; ring
    rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hpos : Complex.exp (I * ((Real.pi : ℂ) / 2)) = I := by
    convert Complex.exp_pi_div_two_mul_I using 2
    ring
  have hneg' : NormedSpace.exp (-(I * ((Real.pi : ℂ) / 2))) = -I := by
    rw [← Complex.exp_eq_exp_ℂ]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hneg
  have hpos' : NormedSpace.exp (I * ((Real.pi : ℂ) / 2)) = I := by
    rwa [← Complex.exp_eq_exp_ℂ]
  have hp : HamiltonianEvolution (diagonal ![(1 : ℂ), 0]) (Real.pi / 2) *ᵥ
      ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] =
      ![-I * (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] := by
    funext i
    fin_cases i <;>
      simp [HamiltonianEvolution, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
        Matrix.mulVec_diagonal, hneg', neg_mul]
  have hq : HamiltonianEvolution negativeDiagonal (Real.pi / 2) *ᵥ
      ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] =
      ![I * (Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] := by
    funext i
    fin_cases i <;>
      simp [negativeDiagonal, HamiltonianEvolution, ← Matrix.diagonal_smul,
        Matrix.exp_diagonal, Matrix.mulVec_diagonal, hpos', neg_mul]
  refine ⟨hp, hq, ?_⟩
  rw [hp, hq]
  simp [dotProduct, Fin.sum_univ_two]
  calc
    _ = (I * I) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 + ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 := by ring
    _ = 0 := by simp [Complex.I_mul_I]

/-- The shifted lift is isometric and its swap Gram recovers the shifted spectrum.
Subtracting the scalar shift recovers the original Hamiltonian exactly. -/
theorem shifted_lift_recovers_spectrum :
    shiftedLiftᴴ * shiftedLift = 1 ∧
    shiftedLiftᴴ * paddingSwap * shiftedLift = diagonal ![(0 : ℂ), 1] ∧
    shiftedLiftᴴ * paddingSwap * shiftedLift - 1 = negativeDiagonal := by
  have h : shiftedLiftᴴ * paddingSwap * shiftedLift = diagonal ![(0 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shiftedLift, paddingSwap, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Matrix.diagonal]
  refine ⟨?_, h, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shiftedLift, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  · rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [negativeDiagonal, Matrix.diagonal, Matrix.one_apply]

/-- One reflection–swap step on the shifted encoding. The factor `I`
is the phase convention of [Childs2010], Theorem 1. -/
def shiftedWalk (ψ : Fin 9 → ℂ) : Fin 9 → ℂ :=
  I • (paddingSwap *ᵥ ((2 : ℂ) • (shiftedLift *ᵥ (shiftedLiftᴴ *ᵥ ψ)) - ψ))

/-- On the lifted zero-energy plane the reflection–swap step sends
`v ↦ iSv` and `Sv ↦ −iv`. The energy-one lift is fixed by swap and
its walk eigenvalue is `i`. -/
theorem shifted_walk_spectral_interface :
    let v := shiftedLift *ᵥ ![1, 0]
    let w := paddingSwap *ᵥ v
    let e := shiftedLift *ᵥ ![0, 1]
    shiftedWalk v = I • w ∧ shiftedWalk w = -I • v ∧
    paddingSwap *ᵥ e = e ∧ shiftedWalk e = I • e := by
  let v : Fin 9 → ℂ := ![0, 0, 1, 0, 0, 0, 0, 0, 0]
  let w : Fin 9 → ℂ := ![0, 0, 0, 0, 0, 0, 1, 0, 0]
  let e : Fin 9 → ℂ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]
  have hv : shiftedLift *ᵥ ![1, 0] = v := by
    ext j
    fin_cases j <;> norm_num [shiftedLift, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he : shiftedLift *ᵥ ![0, 1] = e := by
    ext j
    fin_cases j <;> norm_num [shiftedLift, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsv : paddingSwap *ᵥ v = w := by
    ext j
    fin_cases j <;> norm_num [paddingSwap, v, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hsw : paddingSwap *ᵥ w = v := by
    ext j
    fin_cases j <;> norm_num [paddingSwap, w, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hse : paddingSwap *ᵥ e = e := by
    ext j
    fin_cases j <;> norm_num [paddingSwap, e, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hcv : shiftedLiftᴴ *ᵥ v = ![1, 0] := by
    ext j
    fin_cases j <;> norm_num [shiftedLift, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  have hcw : shiftedLiftᴴ *ᵥ w = 0 := by
    ext j
    fin_cases j <;> norm_num [shiftedLift, w, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  have hce : shiftedLiftᴴ *ᵥ e = ![0, 1] := by
    ext j
    fin_cases j <;> norm_num [shiftedLift, e, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  dsimp only
  rw [hv, he, hsv]
  refine ⟨?_, ?_, hse, ?_⟩
  · rw [shiftedWalk, hcv, hv, two_smul, add_sub_cancel_right, hsv]
  · rw [shiftedWalk, hcw, Matrix.mulVec_zero, smul_zero, zero_sub,
      Matrix.mulVec_neg, hsw, smul_neg, neg_smul]
  · rw [shiftedWalk, hce, he, two_smul, add_sub_cancel_right, hse]

end Qatlib.Papers.ContDiscWalk08
