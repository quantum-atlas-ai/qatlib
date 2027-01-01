/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Decomposition
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The base population consists of symmetric histories

Interactions between symmetric histories are zero. Their weights are
nonnegative reals summing to one, even though general path weights
are complex.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

variable (β γ : Fin p → ℝ)

theorem at_zero (p : ℕ) :
    histories p 0 = Finset.univ.filter (fun a : Bits p => InB0 a) := by
  simp only [histories,Nat.le_zero,symmetric_iff]

theorem total_zero : ∑ x ∈ histories p 0, f β x = 1 := by
  rw [at_zero,symmetric_total]

private theorem norm_pair {a : Bits p} (ha : T a = 0) (r : Fin p) :
    (‖pair β a r‖ : ℂ) = pair β a r := by
  have hl : T a ≤ r.val := by omega
  have hr : T a ≤ r.val+1 := by omega
  rw [pair,← matched a hl,← inner_matched a hr,q_adjoint,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

theorem mass_zero : ∑ x ∈ histories p 0, ‖f β x‖ = 1 := by
  have he (a : Bits p) (ha : a ∈ histories p 0) : (‖f β a‖ : ℂ) = f β a := by
    have hz : T a = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp ha).2
    rw [paired,norm_mul,norm_prod,Complex.ofReal_mul,Complex.ofReal_prod]
    simp only [norm_pair β hz]
    norm_num
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  exact (Finset.sum_congr rfl he).trans (total_zero β)

theorem partition_zero {g : ℝ → ℂ} (h : g 0 = 1) (m : ℕ) (u : Bits p → ℂ) :
    Z β γ g 0 m u = (∑ x ∈ histories p 0, field β u x)^m := by
  unfold Z
  induction m with
  | zero => exact (pow_zero _).symm
  | succ m ih =>
    rw [partition,pow_succ',← ih,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => congrArg (field β u x * ·) ?_
    apply partition_congr
    intro y hy
    rw [at_zero] at hx hy
    rw [attach,interaction,dot_zero γ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2,h,mul_one]

/-- A boundary field of modulus at most one keeps the base sum in the unit disk. -/
theorem base_bound {g : ℝ → ℂ} (h : g 0 = 1) (m : ℕ) {u : Bits p → ℂ}
    (hu : ∀ x, ‖u x‖ ≤ 1) : ‖Z β γ g 0 m u‖ ≤ 1 := by
  rw [partition_zero β γ h,norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mass_zero β).le)
  apply Finset.sum_le_sum
  intro x _
  rw [field,norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu x) (norm_nonneg (f β x))

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
