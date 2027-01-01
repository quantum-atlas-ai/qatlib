/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Trajectory

/-!
# QLanczos midpoint and normalization identities

The exact-time identities of arXiv:1901.07653v3, main text p. 5 and
supplementary Eqs. (59)–(63), follow from the fixed Hermitian filter.
A midpoint index exists for two even labels and for two odd labels.
The identities require no linear independence of the sampled states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Moments

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι}
open Trajectory

variable {l k r : ℕ}

/-- The raw overlap depends only on the sum of the two time indices. -/
theorem raw_overlap_sum (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) (l k : ℕ) :
    ⟪raw H τ ψ l, raw H τ ψ k⟫_ℂ = ⟪ψ, raw H τ ψ (l+k)⟫_ℂ := by
  rw [raw_add]
  exact Pencil.ham_symmetric (hermitian hH (l*τ)) ψ (raw H τ ψ k)

/-- The raw energy entry also depends only on the sum, since H commutes
with its own exponential. -/
theorem raw_energy_sum (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) (l k : ℕ) :
    ⟪raw H τ ψ l, hamCLM H (raw H τ ψ k)⟫_ℂ =
      ⟪ψ, hamCLM H (raw H τ ψ (l+k))⟫_ℂ := by
  rw [raw_add, ham_apply H, ham_apply H, ← act_mul H (filterOp H (l*τ)),
    (filter_commute H _).eq, act_mul]
  exact Pencil.ham_symmetric (hermitian hH (l*τ)) ψ (act H (raw H τ ψ k))

/-- Main-text overlap formula for the unnormalized sequence. -/
theorem raw_overlap (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) (hm : l+k = 2*r) :
    ⟪raw H τ ψ l,raw H τ ψ k⟫_ℂ = (‖raw H τ ψ r‖ : ℂ)^2 := by
  rw [raw_overlap_sum hH,hm,two_mul,← raw_overlap_sum hH,inner_self_eq_norm_sq_to_K]
  rfl

/-- Main-text Hamiltonian formula for the unnormalized sequence. -/
theorem raw_energy (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) (hm : l+k = 2*r) :
    ⟪raw H τ ψ l,hamCLM H (raw H τ ψ k)⟫_ℂ =
      ⟪raw H τ ψ r,hamCLM H (raw H τ ψ r)⟫_ℂ := by
  rw [raw_energy_sum hH,hm,two_mul,← raw_energy_sum hH]

/-- Equation (61). Here n_l is a reciprocal norm, so its square at the
midpoint is in the denominator. -/
theorem overlap (hH : H.IsHermitian) (τ : ℝ) (ψ : State ι) (hm : l+k = 2*r) :
    ⟪column H τ ψ l,column H τ ψ k⟫_ℂ =
      ((factor H τ ψ l * factor H τ ψ k / factor H τ ψ r ^ 2 : ℝ) : ℂ) := by
  rw [column_eq,column_eq,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    raw_overlap hH τ ψ hm,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    show factor H τ ψ r = ‖raw H τ ψ r‖⁻¹ from rfl,Complex.ofReal_inv,inv_pow,div_inv_eq_mul,mul_assoc]

private theorem scaled_energy (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l k : ℕ) :
    ⟪column H τ ψ l,hamCLM H (column H τ ψ k)⟫_ℂ =
      (factor H τ ψ l : ℂ) * (factor H τ ψ k : ℂ) *
      ⟪raw H τ ψ l,hamCLM H (raw H τ ψ k)⟫_ℂ := by
  rw [column_eq,column_eq,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,mul_assoc]

/-- Equation (62). The overlap multiplies a *normalized* midpoint energy. -/
theorem energy (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (hm : l+k = 2*r) :
    ⟪column H τ ψ l,hamCLM H (column H τ ψ k)⟫_ℂ =
      ⟪column H τ ψ l,column H τ ψ k⟫_ℂ *
      ⟪column H τ ψ r,hamCLM H (column H τ ψ r)⟫_ℂ := by
  rw [scaled_energy,scaled_energy,raw_energy hH τ ψ hm,overlap hH τ ψ hm,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  have hn : (factor H τ ψ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos H τ hψ r).ne'
  rw [← pow_two,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]

/-- Equation (63). The one-step update of the reciprocal normalization
uses the diagonal expectation of the two-step filter. -/
theorem recurrence (hH : H.IsHermitian) (τ : ℝ) (hψ : ψ ≠ 0) (r : ℕ) :
    1 / (factor H τ ψ (r+1) : ℂ)^2 =
      ⟪column H τ ψ r,act (filterOp H (2*τ)) (column H τ ψ r)⟫_ℂ /
        (factor H τ ψ r : ℂ)^2 := by
  have hf : act (filterOp H (2*τ)) (raw H τ ψ r) = raw H τ ψ (2+r) := by
    rw [raw_add,Nat.cast_ofNat]
  have he := raw_overlap hH τ ψ (l := r) (k := 2+r) (r := r+1) (by omega)
  rw [column_eq,act_smul,hf,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    he,← mul_assoc,← pow_two]
  have hn : (factor H τ ψ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos H τ hψ r).ne'
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn), factor,Complex.ofReal_inv,
    inv_pow,div_inv_eq_mul,one_mul]

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Moments
