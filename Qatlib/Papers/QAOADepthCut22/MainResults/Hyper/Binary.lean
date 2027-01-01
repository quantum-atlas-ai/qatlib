/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The q = 2 specialization

This checks both the finite and the limiting formulas against
the binary definitions in Section 3 of arXiv:2110.14206v3. In
particular, the finite prefactor is i√D/2 as printed in Eq. (3.8).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p : ℕ} (β γ : Fin p → ℝ)

/-- One other vertex per edge gives the original MaxCut message. -/
theorem binary_message (D m : ℕ) : message 1 β γ D m = HD β γ D m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext a
    rw [message,ih]
    change _ = (∑ b, f β b * HD β γ D m b *
      (Real.cos (dot (Gamma γ) a b / Real.sqrt D) : ℂ))^D
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Bits p)) _ _ fun b => ?_
    simp only [weight,product,attached,Fin.prod_univ_one,pair_spin,dot]
    rfl

private theorem binary_scale :
    Real.sqrt (2 * (((1:ℕ):ℝ)+1)) = 2 := by
  rw [show (2:ℝ)*(((1:ℕ):ℝ)+1) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Eq. (8.8) at q = 2 gives the original finite-degree value. -/
theorem binary_finite (D : ℕ) : finiteValue 1 β γ D = nuPF β γ D := by
  unfold finiteValue nuPF
  rw [show (1:ℕ)+1 = 2 by rfl]
  rw [Real.sqrt_div (Nat.cast_nonneg D),binary_scale,Complex.ofReal_div,
    Complex.ofReal_ofNat,← mul_div_assoc,binary_message]
  congr 1
  rw [← (finTwoArrowEquiv (Bits p)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [phase,product,weight,Fin.prod_univ_two,finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,pair_spin,dot,middle]
  ring

/-- The entrywise powers of order one leave Eq. (3.10) unchanged. -/
theorem binary_correlation (m : ℕ) : correlation 1 β γ m = G β γ m := by
  induction m with
  | zero =>
    funext j l
    change moment β (fun _ => 1) j l = ∑ a, f β a * (sgn (a j) (a l) : ℂ)
    simp only [moment,mul_one]
  | succ m ih =>
    funext j l
    rw [correlation,ih]
    change _ = ∑ a, f β a * (sgn (a j) (a l) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ u, ∑ v,
        G β γ m u v * (Gamma γ u : ℂ) * (Gamma γ v : ℂ) * (sgn (a u) (a v) : ℂ))
    simp only [moment,exponent,pow_one]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- Eq. (8.10) at q = 2 agrees exactly with Eq. (3.11). -/
theorem binary_infinite : infiniteValue 1 β γ = nuPInf β γ := by
  rw [infiniteValue,binary_scale,Complex.ofReal_ofNat,binary_correlation]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
