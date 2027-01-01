/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear driver with any fixed scale constant

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

variable {J K : ℝ}

/-- Bound the diagonal operator norm by a pointwise bound on the classical costs. -/
theorem cost_norm {A : ℝ} (ha : 0 ≤ A) (hf : ∀ x, |f x| ≤ A) :
    ‖costHamiltonian f‖ ≤ A := by
  rw [costHamiltonian,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg ha).mpr fun x => by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hf x

/-- The product formula's numerator for a linear driver and polynomial problem cost. -/
theorem numerator (hn : 1 ≤ (n:ℝ)) (ht : 1 ≤ T) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hh : ∀ x, |h x| ≤ J*n) (hf : ∀ x, |f x| ≤ K*(n:ℝ)^k) :
    T*‖costHamiltonian f - initialHamiltonian h‖ +
      T^2*‖initialHamiltonian h‖*‖costHamiltonian f‖ ≤
      T^2*(J+K+J*K)*(n:ℝ)^(k+1) := by
  have ht0 : 0 ≤ T := by linarith
  have h1 : ‖initialHamiltonian h‖ ≤ J*n := by
    rw [initialHamiltonian,CStarRing.norm_mul_coe_unitary _ ⟨_,hadamardN_unitary n⟩,
      CStarRing.norm_coe_unitary_mul ⟨_,hadamardN_unitary n⟩]
    exact cost_norm (by positivity) hh
  have h2 := cost_norm (by positivity) hf
  have h3 := (norm_sub_le _ _).trans (add_le_add h2 h1)
  have h4 : T ≤ T^2 := by nlinarith
  have h5 : (n:ℝ)^k ≤ (n:ℝ)^(k+1) := pow_le_pow_right₀ hn (by omega)
  have h6 : (n:ℝ) ≤ (n:ℝ)^(k+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hn (by omega : 1 ≤ k+1))
  calc
    _ ≤ T*(K*(n:ℝ)^k+J*n)+T^2*(J*n)*(K*(n:ℝ)^k) := by gcongr
    _ ≤ T^2*(K*(n:ℝ)^(k+1)+J*(n:ℝ)^(k+1))+T^2*(J*n)*(K*(n:ℝ)^k) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- Step count before rounding up to a whole grid. -/
def steps (J K T ε : ℝ) (n k : ℕ) :=
  T^2*(J+K+J*K)*(n:ℝ)^(k+1)/(ε/2)+1

/-- One grid suffices for every choice of cost evaluators at the given accuracy. -/
theorem grid (hn : 1 ≤ (n:ℝ)) (ht : 1 ≤ T) (hj : 0 ≤ J) (hk : 0 ≤ K) (he : 0 < ε)
    (hh : ∀ x, |h x| ≤ J*n) (hf : ∀ x, |f x| ≤ K*(n:ℝ)^k) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ steps J K T ε n k ∧
      (adiabaticGateWord h f T r r).length = 4*r ∧
      ‖target h f T - (adiabaticGateWord h f T r r).prod‖ ≤ ε/2 := by
  obtain ⟨r,hr,hs,hl,hw⟩ := adiabaticGateWord_budget h f
    (lt_of_lt_of_le zero_lt_one ht) (half_pos he)
  have hu := div_le_div_of_nonneg_right (numerator hn ht hj hk hh hf) (half_pos he).le
  exact ⟨r,hr,hs.trans (add_le_add_left hu 1),hl,hw⟩

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
