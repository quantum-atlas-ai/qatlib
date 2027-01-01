/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bound on the affine adiabatic error numerator
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

variable {B A g : ℝ}

/-- Both individual error terms fit under one inverse-cubic bound
provided the two comparison parameters are at least one. -/
theorem cost_estimate (hA : 1 ≤ A) (hB : 1 ≤ B) (hg : 0 < g) (ha : g⁻¹ ≤ A)
    (hu : 0 ≤ u) (hb : u ≤ B) : Data.cost g u ≤ 52*A^3*B^2 := by
  have hp := zero_le_one.trans hA
  have ht := zero_le_one.trans hB
  have hf := (pow_le_pow_left₀ (inv_nonneg.mpr hg.le) ha 2).trans
    (pow_le_pow_right₀ hA (by decide : 2 ≤ 3))
  have hs₀ := pow_le_pow_right₀ hB (by decide : 1 ≤ 2)
  rw [pow_one] at hs₀
  have hs := hb.trans hs₀
  have hm := mul_le_mul hf hs hu (pow_nonneg hp _)
  have he := mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hg.le) ha 3)
    (pow_le_pow_left₀ hu hb 2) (sq_nonneg _) (pow_nonneg hp _)
  unfold Data.cost
  linarith only [hm,he]

/-- Collect the complete dependence on n in elementary form. -/
theorem timescale (q n k : ℕ) (A : ℝ) :
    52*((n:ℝ)^k*exp (n*A))^3*(2*sizeBound q n)^2 =
      208*((q:ℝ)+2)^2*(n:ℝ)^(k*3+6)*exp (n*(3*A)) := by
  unfold sizeBound
  rw [show (n:ℝ)*(3*A) = ((3:ℕ):ℝ)*(n*A) by push_cast;ring,exp_nat_mul (n*A) 3,
    pow_add,pow_mul]
  ring

/-- The inverse gap is bounded by the reciprocal of the exact
polynomially corrected exponential. -/
theorem inverse_gap (hn : 0 < n) (he : exp (-(n*A))/(n:ℝ)^k ≤ g) :
    0 < g ∧ g⁻¹ ≤ (n:ℝ)^k*exp (n*A) := by
  have hg := (show 0 < exp (-(n*A))/(n:ℝ)^k by positivity).trans_le he
  refine ⟨hg,(inv_anti₀ (by positivity) he).trans_eq ?_⟩
  rw [exp_neg,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,inv_inv]

/-- A polynomial times exp(3nS₀) gives a sufficient numerator. -/
theorem finite_cost (hq : 3 ≤ q) (hn : 4 ≤ n) (hA : 0 < A)
    (he : exp (-(n*A))/(n:ℝ)^k ≤ allGap q n) :
    Data.cost (allGap q n) ‖speed q n‖ ≤
      208*((q:ℝ)+2)^2*(n:ℝ)^(k*3+6)*exp (n*(3*A)) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := k))
    (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hA.le))
  have h₂ : 1 ≤ 2*sizeBound q n := by
    unfold sizeBound
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α := ℝ) q])
        (one_le_pow₀ hp))
  obtain ⟨hg,hb⟩ := inverse_gap (by omega) he
  rw [← timescale]
  exact cost_estimate h₁ h₂ hg hb (norm_nonneg _) (speed_bound hq hn)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
