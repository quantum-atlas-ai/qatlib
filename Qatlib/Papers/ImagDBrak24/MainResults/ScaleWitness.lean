/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-level test of the constant in Equation (213)

For arXiv:2412.04554v2 take `A = diag(0,32)`, `B = |+⟩⟨+|`,
`α = 1`, `β = 64`, and `√s = π/128`. The first Hamiltonian pulse
is exactly the identity. Thus the product is the identity, while
the target exponential has a nontrivial phase on an eigenvector.
The claimed bound with the two divisors is too small. The error
order of Equation (212) is proved separately in `ReweightedProduct`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ScaleWitness

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RiemannQITE25.MainResults.ProductOrder
open Qatlib.Papers.ImagDBrak24.MainResults.ReweightedProduct
open Qatlib.Papers.AnalogDigital96.MainResults (matrix_exp_mulVec_of_eigen)

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- A Hamiltonian for which the scaled pulse completes an exact turn. -/
def hamiltonian : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 32]

/-- The projector on the equal real superposition. -/
def projector : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/2, 1/2]

private def bracket : M := commutator hamiltonian projector

/-- The input matrices are Hermitian, and the second is idempotent. -/
theorem source_data : hamiltonian.IsHermitian ∧ projector.IsHermitian ∧
    projector * projector = projector := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hamiltonian, Matrix.diagonal_apply]
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [projector]
  · norm_num [projector, Matrix.mul_fin_two]

private theorem bracket_eq : bracket = !![0, -16; 16, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bracket, hamiltonian, projector, commutator, Matrix.mul_apply,
      Fin.sum_univ_two, diagonal_apply, vecMul_diagonal]

private theorem pauli_norm (X : M) (h : X * Xᴴ = 1) : ‖X‖ = 1 :=
  CStarRing.norm_coe_unitary (⟨X, Matrix.mem_unitaryGroup_iff.mpr h⟩ : Matrix.unitaryGroup (Fin 2) ℂ)

private theorem double_norms :
    ‖commutator hamiltonian bracket‖ = 512 ∧ ‖commutator projector bracket‖ = 16 := by
  let X : M := !![0, 1; 1, 0]
  let Z : M := !![1, 0; 0, -1]
  have hx : ‖X‖ = 1 := by
    apply pauli_norm
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hz : ‖Z‖ = 1 := by
    apply pauli_norm
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have ha : commutator hamiltonian bracket = (512 : ℂ) • X := by
    rw [bracket_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, hamiltonian, commutator, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul_diagonal]
  have hb : commutator projector bracket = (16 : ℂ) • Z := by
    rw [bracket_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Z, projector, commutator, Matrix.mul_apply, Fin.sum_univ_two]
  rw [ha, hb, norm_smul, norm_smul, hx, hz]
  norm_num

private theorem cancel (X : M) : exp X * exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel, exp_zero]

private theorem pulse_one :
    exp ((((Real.pi / 128 : ℝ) : ℂ) * Complex.I) • ((8 : ℝ) • hamiltonian)) = 1 := by
  rw [hamiltonian, ← diagonal_smul, ← diagonal_smul, exp_diagonal, Pi.exp_def]
  have he : (Real.pi : ℂ) / 128 * Complex.I * (8 * 32) =
      2 * Real.pi * Complex.I := by
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.exp_eq_exp_ℂ.symm, he,
      Complex.exp_two_pi_mul_I]

private theorem product_one :
    scaled hamiltonian projector 1 64 ((Real.pi / 128) ^ 2) = 1 := by
  have ha : Real.sqrt (64 / 1) = 8 := by
    rw [show (64 : ℝ) / 1 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht := Real.sqrt_sq (show 0 ≤ Real.pi / 128 by positivity)
  simp only [scaled, groupProduct, ht, ha, neg_smul]
  let X := (((Real.pi / 128 : ℝ) : ℂ) * Complex.I) • ((8 : ℝ) • hamiltonian)
  have hneg : exp (-X) = 1 := by simpa only [show exp X = 1 from pulse_one, one_mul] using cancel X
  rw [pulse_one, hneg, one_mul, mul_one, cancel]

private theorem eigen_lower (A : M) (u : Fin 2 → ℂ) (c : ℂ) (hu : u ≠ 0)
    (he : A *ᵥ u = c • u) : ‖c‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro h
    exact hu (congrArg WithLp.ofLp h))
  have h := A.l2_opNorm_mulVec v
  change ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖v‖ at h
  rw [he, WithLp.toLp_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h hv

private theorem sin_lower (s : ℝ) :
    Real.sin (16 * s) ≤ ‖(1 : M) - exp ((-s) • bracket)‖ := by
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [v] at this
  have hb : bracket *ᵥ v = (-16 * Complex.I) • v := by
    rw [bracket_eq]
    funext i
    fin_cases i <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.I_mul_I, mul_assoc]
  let w : ℂ := Complex.exp (((16 * s : ℝ) : ℂ) * Complex.I)
  have he : exp ((-s) • bracket) *ᵥ v = w • v := by
    apply matrix_exp_mulVec_of_eigen
    rw [smul_mulVec, hb, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    change ((-s : ℝ) : ℂ) * (-16 * Complex.I) = ((16 * s : ℝ) : ℂ) * Complex.I
    push_cast
    ring
  have ha : ((1 : M) - exp ((-s) • bracket)) *ᵥ v = (1 - w) • v := by
    rw [sub_mulVec, one_mulVec, he, sub_smul, one_smul]
  have hl : Real.sin (16 * s) ≤ ‖1 - w‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
    exact (Complex.exp_ofReal_mul_I_im _).symm.le.trans (le_abs_self _)
  exact hl.trans (eigen_lower _ v _ hv ha)

private theorem strict_gap :
    192 * (Real.pi / 128) ^ 3 < Real.sin (16 * (Real.pi / 128) ^ 2) := by
  let t := Real.pi / 128
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 / 32 := by unfold t; linarith [Real.pi_le_four]
  have hx : 16 * t ^ 2 ≤ 1 := by nlinarith
  have hy := pow_le_pow_of_le_one (show 0 ≤ 16 * t ^ 2 by positivity) hx
    (show (1 : ℕ) ≤ 3 by decide)
  rw [pow_one] at hy
  change 192 * t ^ 3 < Real.sin (16 * t ^ 2)
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg t), pow_pos ht 2, hy,
    Real.sin_ge_sub_cube (show 0 ≤ 16 * t ^ 2 by positivity)]

/-- The right side of Equation (213), as printed with divisors, is strictly
smaller than the true operator-norm error on this Hermitian instance. -/
theorem equation213_counterexample :
    let s := (Real.pi / 128) ^ 2
    let A := hamiltonian
    let B := projector
    let C := commutator A B
    let α : ℝ := 1
    let β : ℝ := 64
    0 < s ∧ s ≤ 1 ∧
    s ^ ((3 : ℝ) / 2) *
        (‖commutator A C‖ / Real.sqrt (β / α) + ‖commutator B C‖ / Real.sqrt (α / β)) <
      ‖groupProduct (α⁻¹ • A) (β⁻¹ • B) (α * β * s) - exp ((-s) • C)‖ := by
  intro s A B C α β
  have hs : 0 < s := by unfold s; positivity
  have hu : s ≤ 1 := by
    have h : 0 < Real.pi := Real.pi_pos
    unfold s
    nlinarith [Real.pi_le_four]
  have hp : s ^ ((3 : ℝ) / 2) = (Real.pi / 128) ^ 3 := by
    rw [show s = (Real.pi / 128) ^ 2 from rfl, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have h1 : Real.sqrt (β / α) = 8 := by
    rw [show β / α = 8 ^ 2 by norm_num [α, β], Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (α / β) = 1 / 8 := by
    rw [show α / β = (1 / 8) ^ 2 by norm_num [α, β], Real.sqrt_sq (by norm_num)]
  have hc : ‖commutator A C‖ = 512 ∧ ‖commutator B C‖ = 16 := double_norms
  refine ⟨hs, hu, ?_⟩
  rw [rescale A B (show 0 < α by norm_num [α]) (show 0 < β by norm_num [β]),
    hp, h1, h2, hc.1, hc.2]
  have he : scaled A B α β s = 1 := product_one
  rw [he, show 512 / (8 : ℝ) + 16 / (1 / 8) = 192 by norm_num, mul_comm]
  exact strict_gap.trans_le (sin_lower s)

end Qatlib.Papers.ImagDBrak24.MainResults.ScaleWitness
