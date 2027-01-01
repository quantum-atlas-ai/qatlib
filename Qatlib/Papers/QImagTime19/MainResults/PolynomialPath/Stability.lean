/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Raw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Control the normalization error of a perturbed filter step
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (endpoint endpoint_succ endpoint_zero pairSum pairSum_eq)

variable {I : Type} [Fintype I] [DecidableEq I]
    {U : ℕ → Matrix I I ℂ} {ψ : State I} {L : ℕ}

variable {x y : State I} {K H : Matrix I I ℂ} {τ δ : ℝ}

omit [DecidableEq I] in
private theorem restored (hy : y ≠ 0) : (‖y‖:ℂ) • normalize y = y := by
  rw [normalize,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hy)),one_smul]

omit [DecidableEq I] in
theorem stable (hx : 1 ≤ 2*‖x‖) (h : ‖x-y‖ ≤ δ) (hd : δ ≤ 1/4) :
    y ≠ 0 ∧ ‖normalize x - normalize y‖ ≤ 4*δ := by
  have hz : 0 < ‖x‖ := by linarith
  have hy : y ≠ 0 := norm_pos_iff.mp (by linarith [norm_sub_norm_le x y])
  have hm : ‖y - (‖x‖:ℂ) • normalize y‖ ≤ ‖x-y‖ := by
    calc
      _ = ‖(‖y‖:ℂ) • normalize y - (‖x‖:ℂ) • normalize y‖ := by rw [restored hy]
      _ ≤ _ := by
        rw [←sub_smul,←Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
          norm_normalize_eq_one hy,mul_one,abs_sub_comm]
        exact abs_norm_sub_norm_le x y
  have he : ‖x‖ * ‖normalize x - normalize y‖ ≤ 2*δ := by
    rw [←Real.norm_of_nonneg (norm_nonneg x),←Complex.norm_real,←norm_smul,
      smul_sub,restored (norm_pos_iff.mp hz)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      ((add_le_add h (hm.trans h)).trans_eq (two_mul δ).symm)
  refine ⟨hy,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hx (norm_nonneg (normalize x - normalize y))]

variable [Nonempty I]

/-- The lower bound on the ideal output norm holds before perturbation. -/
theorem nonzero (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1)
    (hK : ‖filterOp H τ - K‖ ≤ δ) (hd : δ ≤ 1/4) :
    act K x ≠ 0 ∧ ‖imaginaryStep H τ x - normalize (act K x)‖ ≤ 4*δ := by
  have he : Real.exp (1/2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at h
    exact h
  have hh := (LocalSolver.inverse_bound hH ht hx).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  refine stable hh ?_ hd
  have hm : act (filterOp H τ - K) x = act (filterOp H τ) x - act K x := by
    simp [act,Matrix.sub_mulVec]
  change ‖act (filterOp H τ) x - act K x‖ ≤ δ
  rw [←hm]
  have hu : ‖act (filterOp H τ - K) x‖ ≤ ‖filterOp H τ - K‖ * ‖x‖ :=
    Matrix.l2_opNorm_mulVec _ _
  rw [hx,mul_one] at hu
  exact hu.trans hK

theorem compare (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hK : ‖filterOp H τ - K‖ ≤ δ) (hd : δ ≤ 1/4) :
    ‖imaginaryStep H τ x - normalize (act K y)‖ ≤ Real.exp (2*|τ|)*‖x-y‖ + 4*δ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (imaginaryStep H τ y) _).trans
    (add_le_add (LocalSolver.filter_stability hH τ hx hy) (nonzero hH ht hy hK hd).2)

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
