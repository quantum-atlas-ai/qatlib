/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Reflection sign and order in DB-QITE

[GroundDBrak24], Eq. (13), gives a negative rank-one phase in its
warm-start DB-QITE step. A two-dimensional Hamiltonian and an exact
unitary warm start make the energy increase for every sufficiently
small positive step. The calculation uses actual matrix exponentials.

The positive reflection associated with the current state has an exact
ordinary circuit-to-state identity. For Eq. (12), the corrected order
implements the reflection on any initial vector. A two-dimensional
unitary reached by the prescribed identity-rooted recursion supplies
an explicit operator witness for the printed reversed order.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.QiteWarmSign

open Matrix
open scoped Matrix

/-- The diagonal qubit Hamiltonian with energy zero on the reference state. -/
def hamiltonian : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

/-- The rank-one projector onto the reference state. -/
def reference : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

/-- The normalization factor of the two-dimensional Hadamard matrix. -/
def hadamardScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The warm start preparing the equal superposition from the reference. -/
def warm : Matrix (Fin 2) (Fin 2) ℂ := hadamardScale • !![1, 1; 1, -1]

/-- The printed warm-start step of [GroundDBrak24], Eq. (13).
The real variable `r` is the square root of the time step. -/
def printed (H P U : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let t := Complex.I * (r : ℂ)
  NormedSpace.exp (t • H) * Uᴴ * NormedSpace.exp (-t • P) * U *
    NormedSpace.exp (-t • H) * U

/-- The energy in the state prepared from the reference by the given matrix. -/
def energy (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ((Uᴴ * hamiltonian * U) 0 0).re

/-- The real Hadamard normalization squares to one half. -/
private theorem scale_real_sq : ((Real.sqrt 2)⁻¹ : ℝ)^2 = (1/2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The complex embedding of the Hadamard normalization has the same square. -/
private theorem scale_sq : hadamardScale^2 = (1/2 : ℂ) := by
  calc
    hadamardScale^2 = ((((Real.sqrt 2)⁻¹ : ℝ)^2 : ℝ) : ℂ) :=
      (Complex.ofReal_pow _ _).symm
    _ = (1/2 : ℂ) := by rw [scale_real_sq]; norm_num

/-- The chosen Hadamard warm start is Hermitian. -/
private theorem warm_hermitian : warmᴴ = warm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [warm, hadamardScale, Matrix.conjTranspose_apply]

/-- The actual Hamiltonian exponential acts diagonally with a phase on the excited basis vector. -/
private theorem hamiltonian_exp (z : ℂ) :
    NormedSpace.exp (z • hamiltonian) = Matrix.diagonal ![1, Complex.exp z] := by
  rw [hamiltonian, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The reference projector exponential acts diagonally with a phase on the reference basis vector. -/
private theorem reference_exp (z : ℂ) :
    NormedSpace.exp (z • reference) = Matrix.diagonal ![Complex.exp z, 1] := by
  rw [reference, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- Hadamard conjugation turns the reference diagonal phase into a symmetric two-by-two matrix. -/
private theorem conjugate_diagonal (z : ℂ) :
    warmᴴ * Matrix.diagonal ![z, 1] * warm =
      !![(z+1)/2, (z-1)/2; (z-1)/2, (z+1)/2] := by
  rw [warm_hermitian, warm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, scale_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
    ring

/-- The chosen warm start is unitary, with its adjoint as a left inverse. -/
theorem warm_unitary : warmᴴ * warm = 1 := by
  have hd : Matrix.diagonal (![1, 1] : Fin 2 → ℂ) = 1 := by
    have hfun : (![1, 1] : Fin 2 → ℂ) = (fun _ => 1) := by
      funext i
      fin_cases i <;> rfl
    rw [hfun, Matrix.diagonal_one]
  have hc := conjugate_diagonal 1
  rw [hd, Matrix.mul_one] at hc
  refine hc.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

/-- For the chosen Hamiltonian the energy equals the excited-state Born probability. -/
private theorem energy_eq_excited (U : Matrix (Fin 2) (Fin 2) ℂ) :
    energy U = Complex.normSq (U 1 0) := by
  norm_num [energy, hamiltonian, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re]

/-- The warm-start energy is one half. -/
theorem warm_energy : energy warm = 1/2 := by
  rw [energy_eq_excited]
  norm_num [warm, hadamardScale, Complex.normSq_apply]

/-- The printed step gives an exact excited-state amplitude in terms of the two scalar phases. -/
private theorem printed_amplitude (r : ℝ) :
    printed hamiltonian reference warm r 1 0 =
      hadamardScale * (1 + (Complex.exp (-(Complex.I * (r : ℂ))) -
        Complex.exp (Complex.I * (r : ℂ)))/2) := by
  let t := Complex.I * (r : ℂ)
  let w := Complex.exp t
  let q := Complex.exp (-t)
  have hp : w*q = 1 := by
    change Complex.exp t * Complex.exp (-t) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [printed, hamiltonian_exp, reference_exp, hamiltonian_exp]
  have group :
      Matrix.diagonal ![1, w] * warmᴴ * Matrix.diagonal ![q, 1] * warm *
        Matrix.diagonal ![1, q] * warm =
      Matrix.diagonal ![1, w] * (warmᴴ * Matrix.diagonal ![q, 1] * warm) *
        Matrix.diagonal ![1, q] * warm := by noncomm_ring
  change (Matrix.diagonal ![1, w] * warmᴴ * Matrix.diagonal ![q, 1] * warm *
    Matrix.diagonal ![1, q] * warm) 1 0 = hadamardScale * (1 + (q - w)/2)
  rw [group, conjugate_diagonal]
  norm_num [warm, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  linear_combination (hadamardScale * (q+2) / 2) * hp

/-- For every real step scale, the original negative phase gives a final
energy equal to one half plus one half of the squared sine. -/
theorem printed_energy (r : ℝ) :
    energy (printed hamiltonian reference warm r) = (1 + (Real.sin r)^2) / 2 := by
  rw [energy_eq_excited, printed_amplitude]
  have hre : (Complex.exp (-(Complex.I * (r : ℂ))) -
      Complex.exp (Complex.I * (r : ℂ))).re = 0 := by
    simp [Complex.exp_re, Complex.mul_im, Complex.mul_re]
  have him : (Complex.exp (-(Complex.I * (r : ℂ))) -
      Complex.exp (Complex.I * (r : ℂ))).im = -2 * Real.sin r := by
    simp [Complex.exp_im, Complex.mul_im, Complex.mul_re]
    ring
  rw [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, hadamardScale, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, hre, him, zero_div, add_zero, zero_mul]
  linear_combination (1+(Real.sin r)^2) * scale_real_sq

/-- On the normalized Hadamard warm start, the printed recursion strictly
increases the energy for each step scale between zero and pi. -/
theorem printed_step_heats (r : ℝ) (hr : 0 < r) (hpi : r < Real.pi) :
    energy warm < energy (printed hamiltonian reference warm r) := by
  rw [warm_energy, printed_energy]
  nlinarith only [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hr hpi)]

/-- The strict increase also holds in the printed time variable `s=r²`
for every positive step smaller than pi squared. -/
theorem printed_small_steps_heat (s : ℝ) (hs : 0 < s) (hsmall : s < Real.pi^2) :
    energy warm < energy (printed hamiltonian reference warm (Real.sqrt s)) := by
  apply printed_step_heats (Real.sqrt s) (Real.sqrt_pos.2 hs)
  calc
    Real.sqrt s < Real.sqrt (Real.pi^2) := Real.sqrt_lt_sqrt hs.le hsmall
    _ = Real.pi := Real.sqrt_sq Real.pi_pos.le

open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer exp_conj_unitary)

/-- The reference matrix is the actual rank-one projector onto the first qubit basis vector. -/
theorem reference_is_outer : reference = outer (Pi.single (0 : Fin 2) (1 : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reference, Matrix.diagonal_apply, outer, Pi.single_apply]

/-- The chosen diagonal Hamiltonian is Hermitian. -/
theorem hamiltonian_is_hermitian : hamiltonian.IsHermitian := by
  change hamiltonianᴴ = hamiltonian
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hamiltonian, Matrix.diagonal_apply, Matrix.conjTranspose_apply]

/-- The corrected synthesis applies the positive phase to the projector onto
the state prepared by the current unitary. -/
theorem corrected_step_implements {ι : Type} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (e₀ : ι) (r : ℝ) :
    let t := Complex.I * (r : ℂ)
    let e := Pi.single e₀ (1 : ℂ)
    let ψ := U *ᵥ e
    (NormedSpace.exp (t • H) * U * NormedSpace.exp (t • outer e) * Uᴴ
      * NormedSpace.exp (-t • H) * U) *ᵥ e =
      NormedSpace.exp (t • H) *ᵥ (NormedSpace.exp (t • outer ψ) *ᵥ
        (NormedSpace.exp (-t • H) *ᵥ ψ)) :=
  Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion.dbqite_step_implements
    H U hU e₀ (Complex.I * (r : ℂ))

/-- The projector onto an arbitrary prepared vector is the initial outer product
conjugated by the preparation circuit. -/
theorem outer_conj_arbitrary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    U * outer ψ * Uᴴ = outer (U *ᵥ ψ) := by
  change U * Matrix.vecMulVec ψ (star ψ) * Uᴴ =
    Matrix.vecMulVec (U *ᵥ ψ) (star (U *ᵥ ψ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- The arbitrary-initial-state reflection used by the corrected Eq. (12)
follows the current state under the same preparation unitary. -/
theorem exp_outer_conj_arbitrary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (ψ : ι → ℂ) (t : ℂ) :
    U * NormedSpace.exp (t • outer ψ) * Uᴴ =
      NormedSpace.exp (t • outer (U *ᵥ ψ)) := by
  rw [← exp_conj_unitary U _ hU, Matrix.mul_smul, Matrix.smul_mul, outer_conj_arbitrary]

/-- Corrected circuit synthesis on an arbitrary initial vector `ψ₀`, with
the projector onto the actual current vector in the physical pulse. -/
theorem arbitrary_step_implements {ι : Type} [Fintype ι] [DecidableEq ι]
    (H U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (ψ₀ : ι → ℂ) (r : ℝ) :
    let t := Complex.I * (r : ℂ)
    let ψ := U *ᵥ ψ₀
    (NormedSpace.exp (t • H) * U * NormedSpace.exp (t • outer ψ₀) * Uᴴ
      * NormedSpace.exp (-t • H) * U) *ᵥ ψ₀ =
      NormedSpace.exp (t • H) *ᵥ (NormedSpace.exp (t • outer ψ) *ᵥ
        (NormedSpace.exp (-t • H) *ᵥ ψ)) := by
  dsimp only
  rw [show NormedSpace.exp ((Complex.I * (r : ℂ)) • H) * U *
      NormedSpace.exp ((Complex.I * (r : ℂ)) • outer ψ₀) * Uᴴ =
        NormedSpace.exp ((Complex.I * (r : ℂ)) • H) *
          (U * NormedSpace.exp ((Complex.I * (r : ℂ)) • outer ψ₀) * Uᴴ) from by
    simp only [mul_assoc]]
  rw [exp_outer_conj_arbitrary U hU]
  simp only [← Matrix.mulVec_mulVec]

/-- Eq. (12) with its original adjoint order and positive phase. -/
def printedStandalone (H U : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : Fin 2 → ℂ) (r : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let t := Complex.I * (r : ℂ)
  NormedSpace.exp (t • H) * Uᴴ * NormedSpace.exp (t • outer ψ₀) *
    U * NormedSpace.exp (-t • H) * U

/-- The normalized initial vector used in the standalone recursion. -/
def standaloneInitial : Fin 2 → ℂ := warm *ᵥ Pi.single (0 : Fin 2) (1 : ℂ)

/-- The first update of the printed recursion from the identity. -/
def reachedStandalone : Matrix (Fin 2) (Fin 2) ℂ :=
  printedStandalone hamiltonian 1 standaloneInitial (Real.pi / 2)

/-- The actual positive quarter-turn phase on the excited level is the imaginary unit. -/
private theorem exp_quarter_turn :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  apply Complex.ext
  · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The negative quarter-turn phase is minus the imaginary unit. -/
private theorem exp_neg_quarter_turn :
    Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
  apply Complex.ext
  · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The first printed update expands to a scalar times a signed real matrix. -/
private theorem reached_eval :
    reachedStandalone = ((1 + Complex.I) / 2) • !![1, 1; -1, 1] := by
  have huw : warm * warmᴴ = 1 := by simpa only [warm_hermitian] using warm_unitary
  let t := Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
  have hp :
      NormedSpace.exp (t • outer standaloneInitial) =
        warm * NormedSpace.exp (t • reference) * warmᴴ := by
    unfold standaloneInitial
    rw [reference_is_outer]
    exact (exp_outer_conj_arbitrary warm huw _ t).symm
  have hmid :
      warm * Matrix.diagonal ![Complex.I, 1] * warmᴴ =
        !![(Complex.I+1)/2, (Complex.I-1)/2; (Complex.I-1)/2, (Complex.I+1)/2] := by
    simpa only [warm_hermitian] using conjugate_diagonal Complex.I
  simp only [reachedStandalone, printedStandalone, Matrix.conjTranspose_one, Matrix.mul_one]
  change NormedSpace.exp (t • hamiltonian) * NormedSpace.exp (t • outer standaloneInitial) *
    NormedSpace.exp (-t • hamiltonian) = _
  rw [hp, hamiltonian_exp, reference_exp, hamiltonian_exp]
  dsimp only [t]
  rw [exp_quarter_turn, exp_neg_quarter_turn, hmid]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- The initial state has two equal normalized amplitudes. -/
private theorem start_eval :
    standaloneInitial = ![hadamardScale, hadamardScale] := by
  funext i
  fin_cases i <;> simp [standaloneInitial, warm, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The reached preparation sends the initial superposition to the reference level. -/
private theorem reached_forward_vec :
    reachedStandalone *ᵥ standaloneInitial = ![(1 + Complex.I) * hadamardScale, 0] := by
  rw [reached_eval, start_eval]
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The inverse of the reached circuit sends the same input to the excited level. -/
private theorem reached_backward_vec :
    reachedStandaloneᴴ *ᵥ standaloneInitial = ![0, (1 - Complex.I) * hadamardScale] := by
  rw [reached_eval, start_eval]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      map_div₀, htwo]
  ring

/-- The forward state has the reference projector. -/
private theorem forward_projector :
    outer ![(1 + Complex.I) * hadamardScale, 0] = reference := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [outer, reference, Matrix.diagonal_apply, hadamardScale, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 from by norm_num)]

/-- The reverse state has the excited-level projector. -/
private theorem backward_projector :
    outer ![0, (1 - Complex.I) * hadamardScale] = hamiltonian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [outer, hamiltonian, Matrix.diagonal_apply, hadamardScale, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 from by norm_num)]

/-- A matrix reached by Eq. (12) from the prescribed identity gives different
operators for the current-state and reversed-order projectors. -/
theorem reachable_projector_order :
    reachedStandalone * outer standaloneInitial * reachedStandaloneᴴ = reference ∧
    reachedStandaloneᴴ * outer standaloneInitial * reachedStandalone = hamiltonian := by
  constructor
  · rw [outer_conj_arbitrary, reached_forward_vec, forward_projector]
  · have h := outer_conj_arbitrary reachedStandaloneᴴ standaloneInitial
    rw [Matrix.conjTranspose_conjTranspose] at h
    rw [h, reached_backward_vec, backward_projector]

/-- The reached circuit has a two-sided unitary inverse. -/
private theorem reached_unitary_pair :
    reachedStandalone * reachedStandaloneᴴ = 1 ∧
      reachedStandaloneᴴ * reachedStandalone = 1 := by
  rw [reached_eval]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, htwo]

/-- On a reachable Eq. (12) unitary, the printed and corrected positive
reflection matrices differ even after allowing a scalar global phase. -/
theorem reachable_reflections_differ (z : ℂ) :
    let t := Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
    reachedStandaloneᴴ * NormedSpace.exp (t • outer standaloneInitial) * reachedStandalone ≠
      z • (reachedStandalone * NormedSpace.exp (t • outer standaloneInitial) * reachedStandaloneᴴ) := by
  dsimp only
  let t := Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
  have hforward : reachedStandalone * NormedSpace.exp (t • outer standaloneInitial) *
      reachedStandaloneᴴ = NormedSpace.exp (t • reference) := by
    rw [exp_outer_conj_arbitrary _ reached_unitary_pair.1, reached_forward_vec, forward_projector]
  have hreverse : reachedStandaloneᴴ * NormedSpace.exp (t • outer standaloneInitial) *
      reachedStandalone = NormedSpace.exp (t • hamiltonian) := by
    have hu : reachedStandaloneᴴ * reachedStandaloneᴴᴴ = 1 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using reached_unitary_pair.2
    have h := exp_outer_conj_arbitrary reachedStandaloneᴴ hu standaloneInitial t
    rw [Matrix.conjTranspose_conjTranspose, reached_backward_vec, backward_projector] at h
    exact h
  change reachedStandaloneᴴ * NormedSpace.exp (t • outer standaloneInitial) * reachedStandalone ≠
    z • (reachedStandalone * NormedSpace.exp (t • outer standaloneInitial) * reachedStandaloneᴴ)
  rw [hreverse, hforward, hamiltonian_exp, reference_exp, show Complex.exp t = Complex.I from exp_quarter_turn]
  intro h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  have hz : Complex.I = z := by simpa [Matrix.diagonal_apply] using h11
  have hbad : (1 : ℂ) = z * Complex.I := by simpa [Matrix.diagonal_apply] using h00
  rw [← hz, Complex.I_mul_I] at hbad
  norm_num at hbad

end Qatlib.Papers.GroundDBrak24.MainResults.QiteWarmSign
