/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lightweight single-qubit Pauli, Hadamard, and Clifford+T kernel (`Fin 2`)

Provides a zero-`Qatlib`-import (`Q = 0`, `P = 0`) single-qubit matrix kernel over `Fin 2`
together with ring-polymorphic Clifford+T generators, exact Pauli twirling and Z-dephasing
identities, the Hadamard Euler decomposition, and the 2×2 positive semidefinite Bloch-norm
inequality.

## Main statements

* `pauli_twirl`, `pauli_twirl_four`, `pauli_twirl_traceless`: exact single-qubit Pauli twirl.
* `hadamard_conj_pauliZ`, `hadamard_conj_pauliX`, `hadamard_conj_pauliY`,
  `hadamardBoolReal_conj_pauliZ`, `hadamardBoolReal_conj_pauliX`: complex (`Fin 2`) and real
  (`Bool`) Hadamard color-change identities.
* `z_dephasing_average`: computational-basis dephasing by averaging identity and Pauli Z.
* `hadamard_euler_scalar`, `hadamard_euler`: exact `S · Rx(π/2) · S` Euler rule for Hadamard.
* `posSemidef_pauli_trace_sq_sum_le`: Bloch-ball trace bound for arbitrary unnormalized 2×2
  positive semidefinite matrices.
* `cliffordTWord_entries_mem`: ring-polymorphic subring entry closure for single-qubit
  Clifford+T words.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.PureStateMath.QubitPauli

open Matrix
open scoped Matrix ComplexOrder

/-- Single-qubit Pauli X matrix over `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli Y matrix over `Fin 2`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli Z matrix over `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The four single-qubit Pauli matrices indexed by `Fin 4` in order `(I, X, Y, Z)`. -/
def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- The single-qubit Z-basis quarter-turn (phase gate `S`) over `Fin 2`. -/
def phaseS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The single-qubit X-basis quarter-turn `Rx(π/2)` up to global phase over `Fin 2`. -/
noncomputable def phaseX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + Complex.I) / 2, (1 - Complex.I) / 2;
     (1 - Complex.I) / 2, (1 + Complex.I) / 2]

/-- The unnormalized 2×2 Walsh–Hadamard matrix over `Fin 2`. -/
def walsh : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The normalized single-qubit Hadamard matrix over `Fin 2`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • walsh

/-- Pauli X is self-adjoint. -/
@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

/-- Pauli Y is self-adjoint. -/
@[simp] theorem pauliY_conjTranspose : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

/-- Pauli Z is self-adjoint. -/
@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- Pauli X squares to the identity. -/
@[simp] theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli Y squares to the identity. -/
@[simp] theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli Z squares to the identity. -/
@[simp] theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli X is unitary. -/
theorem pauliX_unitary : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliX_conjTranspose, pauliX_sq]

/-- Pauli Y is unitary. -/
theorem pauliY_unitary : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliY_conjTranspose, pauliY_sq]

/-- Pauli Z is unitary. -/
theorem pauliZ_unitary : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliZ_conjTranspose, pauliZ_sq]

/-- Pauli X is traceless. -/
@[simp] theorem pauliX_trace : pauliX.trace = 0 := by
  simp [pauliX, Matrix.trace, Fin.sum_univ_two]

/-- Pauli Y is traceless. -/
@[simp] theorem pauliY_trace : pauliY.trace = 0 := by
  simp [pauliY, Matrix.trace, Fin.sum_univ_two]

/-- Pauli Z is traceless. -/
@[simp] theorem pauliZ_trace : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

/-- Hadamard is self-adjoint. -/
@[simp] theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, walsh, Matrix.conjTranspose_apply]

/-- Hadamard squares to the identity. -/
@[simp] theorem hadamard_sq : hadamard * hadamard = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, walsh, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply] <;>
    norm_num <;>
    linear_combination hsq

/-- Hadamard is unitary. -/
theorem hadamard_unitary : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamard_conjTranspose, hadamard_sq]

/-- Pauli `X * Z = -i Y`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli `Z * X = i Y`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli X and Pauli Z anticommute. -/
theorem pauliX_anticomm_pauliZ : pauliX * pauliZ + pauliZ * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]

/-- Pauli X and Pauli Y anticommute. -/
theorem pauliX_anticomm_pauliY : pauliX * pauliY + pauliY * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY]

/-- Pauli Y and Pauli Z anticommute. -/
theorem pauliY_anticomm_pauliZ : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ]

/-- The unnormalized Walsh matrix squares to `2 • 1`. -/
theorem walsh_sq : walsh * walsh = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unnormalized Walsh conjugation sends Pauli Z to `2 • X`. -/
theorem walsh_conj_pauliZ : walsh * pauliZ * walsh = (2 : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unnormalized Walsh conjugation sends Pauli X to `2 • Z`. -/
theorem walsh_conj_pauliX : walsh * pauliX * walsh = (2 : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unnormalized Walsh conjugation sends Pauli Y to `-2 • Y`. -/
theorem walsh_conj_pauliY : walsh * pauliY * walsh = (-2 : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, pauliY, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem inv_sqrt_two_mul_self_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, h]
  norm_num

/-- Hadamard conjugation maps Pauli Z to Pauli X (`H Z H = X`). -/
@[simp] theorem hadamard_conj_pauliZ : hadamard * pauliZ * hadamard = pauliX := by
  rw [hadamard, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex, walsh_conj_pauliZ, smul_smul]
  norm_num

/-- Hadamard conjugation maps Pauli X to Pauli Z (`H X H = Z`). -/
@[simp] theorem hadamard_conj_pauliX : hadamard * pauliX * hadamard = pauliZ := by
  rw [hadamard, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex, walsh_conj_pauliX, smul_smul]
  norm_num

/-- Hadamard conjugation maps Pauli Y to `-Y` (`H Y H = -Y`). -/
@[simp] theorem hadamard_conj_pauliY : hadamard * pauliY * hadamard = -pauliY := by
  rw [hadamard, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex, walsh_conj_pauliY, smul_smul]
  norm_num

/-- Ring-polymorphic unnormalized Walsh matrix on `Bool`. -/
def walshBool {R : Type*} [Ring R] : Matrix Bool Bool R :=
  Matrix.of fun a b => if a && b then -1 else 1

/-- Ring-polymorphic computational-basis phase flip (Pauli Z) on `Bool`. -/
def pauliZBool {R : Type*} [Ring R] : Matrix Bool Bool R :=
  Matrix.diagonal fun b => if b then -1 else 1

/-- Ring-polymorphic computational-basis bit flip (Pauli X) on `Bool`. -/
def pauliXBool {R : Type*} [Ring R] : Matrix Bool Bool R :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- The Boolean Walsh matrix squares to `2 • 1` over any ring `R`. -/
theorem walshBool_sq {R : Type*} [Ring R] :
    (walshBool : Matrix Bool Bool R) * walshBool = (2 : R) • (1 : Matrix Bool Bool R) := by
  ext a b
  cases a <;> cases b <;>
    simp [walshBool, Matrix.mul_apply, one_add_one_eq_two]

/-- Unnormalized Boolean Walsh conjugation sends `pauliZBool` to `2 • pauliXBool` over any ring. -/
theorem walshBool_conj_pauliZ {R : Type*} [Ring R] :
    (walshBool : Matrix Bool Bool R) * pauliZBool * walshBool = (2 : R) • pauliXBool := by
  ext a b
  cases a <;> cases b <;>
    simp [walshBool, pauliZBool, pauliXBool, Matrix.mul_apply, Matrix.diagonal, one_add_one_eq_two]

/-- Unnormalized Boolean Walsh conjugation sends `pauliXBool` to `2 • pauliZBool` over any ring. -/
theorem walshBool_conj_pauliX {R : Type*} [Ring R] :
    (walshBool : Matrix Bool Bool R) * pauliXBool * walshBool = (2 : R) • pauliZBool := by
  ext a b
  cases a <;> cases b <;>
    simp [walshBool, pauliZBool, pauliXBool, Matrix.mul_apply, Matrix.diagonal,
      one_add_one_eq_two, ← neg_add]

/-- Normalized real Hadamard matrix on `Bool`. -/
noncomputable def hadamardBoolReal : Matrix Bool Bool ℝ :=
  (Real.sqrt 2)⁻¹ • walshBool

private theorem inv_sqrt_two_mul_self_real :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]

/-- The real Boolean Hadamard matrix is an involution (`H * H = 1`). -/
@[simp] theorem hadamardBoolReal_sq : hadamardBoolReal * hadamardBoolReal = 1 := by
  rw [hadamardBoolReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_real, walshBool_sq, smul_smul]
  norm_num

/-- Real Boolean Hadamard conjugation maps phase flip (`Z`) to bit flip (`X`). -/
@[simp] theorem hadamardBoolReal_conj_pauliZ :
    hadamardBoolReal * pauliZBool * hadamardBoolReal = pauliXBool := by
  rw [hadamardBoolReal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_real, walshBool_conj_pauliZ, smul_smul]
  norm_num

/-- Real Boolean Hadamard conjugation maps bit flip (`X`) to phase flip (`Z`). -/
@[simp] theorem hadamardBoolReal_conj_pauliX :
    hadamardBoolReal * pauliXBool * hadamardBoolReal = pauliZBool := by
  rw [hadamardBoolReal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self_real, walshBool_conj_pauliX, smul_smul]
  norm_num

/-- Summing conjugation by `I, X, Z, XZ` gives twice the trace times the identity. -/
theorem pauli_twirl (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A + pauliX * A * pauliX + pauliZ * A * pauliZ + pauliX * pauliZ * A * pauliZ * pauliX =
      (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliX, pauliZ, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;>
    simp <;> ring

/-- Summing conjugation over all four Pauli matrices `(I, X, Y, Z)` gives twice the trace
times the identity. -/
theorem pauli_twirl_four (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k : Fin 4, pauliMatrix k * A * (pauliMatrix k)ᴴ =
      (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Fin.sum_univ_four]
  simp only [pauliMatrix, Matrix.conjTranspose_one, pauliX_conjTranspose, pauliY_conjTranspose,
    pauliZ_conjTranspose, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;>
    norm_num <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Every traceless 2×2 matrix is annihilated by the exact Pauli twirl. -/
theorem pauli_twirl_traceless (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.trace = 0) :
    A + pauliX * A * pauliX + pauliZ * A * pauliZ + pauliX * pauliZ * A * pauliZ * pauliX = 0 := by
  simp [pauli_twirl A, h]

/-- Averaging identity and Pauli Z conjugation dephases off-diagonal entries exactly. -/
theorem z_dephasing_average (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (A + pauliZ * A * pauliZ) = Matrix.diagonal (fun i => A i i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliZ, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two] <;>
    norm_num <;> ring

/-- The three Euler factors `S · Rx(π/2) · S` equal the Walsh matrix up to `(1 + i) / 2`. -/
theorem hadamard_euler_scalar :
    phaseS * phaseX * phaseS = ((1 + Complex.I) / 2) • walsh := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseS, phaseX, walsh, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring_nf <;> simp <;> ring

/-- Exact Euler decomposition of the normalized single-qubit Hadamard matrix. -/
theorem hadamard_euler :
    Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) • (phaseS * phaseX * phaseS) = hadamard := by
  have rootPositive : 0 < Real.sqrt 2 := by positivity
  have scale : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have phase : Complex.exp (-((Real.pi : ℂ) / 4) * Complex.I) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, Real.cos_pi_div_four, scale]
    · simp [Complex.exp_im, Complex.mul_re, Complex.mul_im, Real.sin_pi_div_four, scale]
  have product : (1 - Complex.I) * ((1 + Complex.I) / 2) = 1 := by
    apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  rw [hadamard_euler_scalar, hadamard, phase, smul_smul, mul_assoc, product, mul_one]

/-- For any positive semidefinite 2×2 complex matrix (not necessarily trace-one), the sum of
squared real Pauli expectations is at most its squared trace. -/
theorem posSemidef_pauli_trace_sq_sum_le (E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E.PosSemidef) :
    ((E * pauliX).trace.re) ^ 2 + ((E * pauliY).trace.re) ^ 2 + ((E * pauliZ).trace.re) ^ 2 ≤
      (E.trace.re) ^ 2 := by
  have hH : Eᴴ = E := hE.isHermitian
  have h10 : E 1 0 = star (E 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have h00_im : (E 0 0).im = 0 := by
    have := congrFun (congrFun hH 0) 0
    have him := congrArg Complex.im this
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h11_im : (E 1 1).im = 0 := by
    have := congrFun (congrFun hH 1) 1
    have him := congrArg Complex.im this
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h00_nonneg : 0 ≤ (E 0 0).re := by
    have hq := hE.dotProduct_mulVec_nonneg ![1, 0]
    have hre : 0 ≤ (star ![1, 0] ⬝ᵥ E *ᵥ ![1, 0]).re := (RCLike.nonneg_iff.mp hq).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hre
  have hdet : (E 0 1).re ^ 2 + (E 0 1).im ^ 2 ≤ (E 0 0).re * (E 1 1).re := by
    by_cases h0 : (E 0 0).re = 0
    · have h0_eq : E 0 0 = 0 := Complex.ext h0 h00_im
      have h01_zero : E 0 1 = 0 := by
        by_contra hne
        let t : ℝ := -(((E 1 1).re + 1) / (2 * ((E 0 1).re ^ 2 + (E 0 1).im ^ 2)))
        have hpos : 0 < (E 0 1).re ^ 2 + (E 0 1).im ^ 2 := by
          have : (E 0 1).re ≠ 0 ∨ (E 0 1).im ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hne (Complex.ext hall.1 hall.2)
          rcases this with hr | hi <;> positivity
        let v : Fin 2 → ℂ := ![(t : ℂ) * E 0 1, 1]
        have hq := hE.dotProduct_mulVec_nonneg v
        have hre : 0 ≤ (star v ⬝ᵥ E *ᵥ v).re := (RCLike.nonneg_iff.mp hq).1
        have hval : (star v ⬝ᵥ E *ᵥ v).re =
            2 * t * ((E 0 1).re ^ 2 + (E 0 1).im ^ 2) + (E 1 1).re := by
          simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0_eq, h10]
          ring
        rw [hval] at hre
        have hcalc : 2 * t * ((E 0 1).re ^ 2 + (E 0 1).im ^ 2) + (E 1 1).re = -1 := by
          dsimp [t]
          field_simp [hpos.ne']
          ring
        linarith
      simp [h0, h01_zero]
    · have h0pos : 0 < (E 0 0).re := lt_of_le_of_ne h00_nonneg (Ne.symm h0)
      let v : Fin 2 → ℂ := ![-E 0 1, ((E 0 0).re : ℂ)]
      have hq := hE.dotProduct_mulVec_nonneg v
      have hre : 0 ≤ (star v ⬝ᵥ E *ᵥ v).re := (RCLike.nonneg_iff.mp hq).1
      have hval : (star v ⬝ᵥ E *ᵥ v).re =
          (E 0 0).re * ((E 0 0).re * (E 1 1).re - ((E 0 1).re ^ 2 + (E 0 1).im ^ 2)) := by
        simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, h10, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          RCLike.star_def]
        rw [h00_im, h11_im]
        ring
      rw [hval] at hre
      nlinarith
  have htr : E.trace.re = (E 0 0).re + (E 1 1).re := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have htrX : (E * pauliX).trace.re = 2 * (E 0 1).re := by
    simp [pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have htrY : (E * pauliY).trace.re = -2 * (E 0 1).im := by
    simp [pauliY, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have htrZ : (E * pauliZ).trace.re = (E 0 0).re - (E 1 1).re := by
    simp [pauliZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [htr, htrX, htrY, htrZ]
  nlinarith

/-- Single-qubit Clifford+T generator tags for ring-polymorphic synthesis. -/
inductive CliffordTGenerator where
  | hadamard
  | phaseS
  | phaseT
  | pauliX

/-- Evaluate single-qubit Clifford+T generators over any ring `R` given elements `a`
(representing `1 / √2`) and `i` (representing the imaginary unit). -/
def cliffordTMatrix {R : Type*} [Ring R] (a i : R) :
    CliffordTGenerator → Matrix (Fin 2) (Fin 2) R
  | .hadamard => !![a, a; a, -a]
  | .phaseS => !![1, 0; 0, i]
  | .phaseT => !![1, 0; 0, a * (1 + i)]
  | .pauliX => !![0, 1; 1, 0]

/-- Every entry of a finite Clifford+T generator product lies in every subring containing `a`
and `i`. -/
theorem cliffordTWord_entries_mem {R : Type*} [Ring R] (S : Subring R) {a i : R}
    (ha : a ∈ S) (hi : i ∈ S) (word : List CliffordTGenerator) (r c : Fin 2) :
    ((word.map (cliffordTMatrix a i)).prod : Matrix (Fin 2) (Fin 2) R) r c ∈ S := by
  induction word generalizing r c with
  | nil =>
    by_cases h : r = c <;> simp [h]
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine S.sum_mem fun j _ => S.mul_mem ?_ (ih j c)
    cases g <;> fin_cases r <;> fin_cases j <;>
      simp [cliffordTMatrix, ha, hi, S.mul_mem ha (S.add_mem S.one_mem hi)]

end Qatlib.Foundations.PureStateMath.QubitPauli
