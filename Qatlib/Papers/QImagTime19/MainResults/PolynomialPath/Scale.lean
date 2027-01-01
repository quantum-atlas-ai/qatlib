/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A sweep-independent dyadic threshold for the local trajectory error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (retained)
open Qatlib.Papers.QImagTime19.MainResults.ClusterReadout (restrict)

variable {N m n h b L : ℕ} [NeZero m] {B : Finset (Fin m)} {H K : Fin m → Op N}
    {ψ : State (Bits N)} {τ δ β : ℝ}

omit [NeZero m] in
theorem rate (hn : 0 < n) (hβ : |β| ≤ 1) {t : ℕ} (hc : t ≤ h*n) :
    (t:ℝ)*|β/n| ≤ h := by
  rw [abs_div,Nat.abs_cast,←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hβ).trans (by exact_mod_cast hc)

omit [NeZero m] in
private theorem cost_exp {x : ℝ} (hx : x ≤ h) : Real.exp (2*x) ≤ 2^(4*h) := by
  have hh : Real.exp (1/2) ≤ 2 := by
    have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at he
    exact he
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hh (4*h)
  rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  exact (Real.exp_le_exp.mpr (by linarith only [hx])).trans he

omit [NeZero m] in
theorem allowance_bound (hn : 0 < n) (hβ : |β| ≤ 1) {t : ℕ} (hc : t ≤ h*n) (b : ℕ) :
    2 * allowance (β/n) (|β/n|/2^b) t ≤ 2^(3+5*h) / 2^b := by
  have hx := rate hn hβ hc
  have he := cost_exp hx
  have hu : (h:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le
  unfold allowance
  rw [mul_assoc (2:ℝ) (↑t:ℝ) |β/n|]
  calc
    _ = 8 * (Real.exp (2*(t*|β/n|)) * (t*|β/n|)) / 2^b := by ring
    _ ≤ 8 * (2^(4*h) * 2^h) / 2^b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul he (hx.trans hu) (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by rw [←pow_add,show 4*h+h = 5*h by omega,pow_add]; norm_num

omit [NeZero m] in
theorem small (ht : |τ| ≤ 1/2) (hb : 1 ≤ b) : |τ| / 2^b ≤ 1/4 := by
  have hh : (2:ℝ) ≤ 2^b := le_self_pow₀ one_le_two (Nat.ne_of_gt hb)
  rw [div_le_iff₀ (by positivity)]
  linarith only [ht,hh]

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
