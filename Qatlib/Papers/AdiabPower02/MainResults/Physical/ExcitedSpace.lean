/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerBias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy cost of the marked coordinate away from the ground mode

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Early

open ProductState

/-- Energy above the product ground level before the marked defect is added. -/
def costAbove (s : ℝ) (u : Reg n → ℝ) :=
  qform (model (Equiv.refl (Bits n)) s) u - (n*base s) * (u ⬝ᵥ u)

/-- Excitation count is precisely the excess energy in units of the splitting. -/
theorem count (s : ℝ) (u : Reg n → ℝ) :
    splitSize s * (∑ x : Reg n, (weight x:ℝ)*(wave s x ⬝ᵥ u)^2) =
      scale s ^ n * costAbove s u := by
  unfold costAbove
  rw [mul_sub,← ProductState.spectrum,mul_left_comm _ (n*base s),← bilinear,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [dotProduct_comm u,label]
  ring

/-- On the orthogonal complement, no term of the expansion is lost on
inserting an inverse occupation. -/
theorem trace_bound (u : Reg n → ℝ) (hu : wave s (origin n) ⬝ᵥ u = 0) :
    (scale s ^ n * u (allOnes n))^2 ≤
    (∑ x : Reg n, wave s x (allOnes n)^2 / (weight x:ℝ)) *
      ∑ x : Reg n, (weight x:ℝ)*(wave s x ⬝ᵥ u)^2 := by
  rw [← expand]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity)
  intro x _
  apply le_of_eq
  by_cases hx : weight x = 0
  · rw [zero_weight.mp hx,hu]
    ring
  have h : (weight x:ℝ) ≠ 0 := by exact_mod_cast hx
  field_simp

/-- Relative bound with a uniform margin on the whole initial half-path. -/
theorem defect (hn : 100 ≤ n) (hs : s ∈ Icc (0:ℝ) (1/2)) (u : Reg n → ℝ)
    (hu : wave s (origin n) ⬝ᵥ u = 0) :
    s * ((n:ℝ)+1) * u (allOnes n)^2 ≤ (15/16) * costAbove s u := by
  have h := corner_bound hn hs
  have h0 := pow_pos (scale_pos hs.1) n
  apply le_of_mul_le_mul_left _ (pow_pos h0 2)
  have ht := mul_le_mul_of_nonneg_left (trace_bound u hu)
    (mul_nonneg hs.1 (show 0 ≤ (n:ℝ)+1 by positivity))
  have hd := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ∑ x : Reg n, (weight x:ℝ)*(wave s x ⬝ᵥ u)^2 from
      Finset.sum_nonneg fun _ _ => by positivity)
  have he := congrArg (fun y : ℝ => (15/16) * scale s ^ n * y) (count s u)
  linarith only [ht,hd,he]

/-- An orthogonal vector excites at least one spin. -/
theorem price (hs : 0 ≤ s) (u : Reg n → ℝ) (hu : wave s (origin n) ⬝ᵥ u = 0) :
    splitSize s * (u ⬝ᵥ u) ≤ costAbove s u := by
  apply le_sub_iff_add_le.mpr
  rw [← add_mul,add_comm (splitSize s)]
  apply lower hs
  intro x hx
  have hn : x ≠ origin n := by rintro rfl; exact hx hu
  have hw : 1 ≤ (weight x:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt zero_weight.mp hn)
  exact add_le_add_right (le_mul_of_one_le_right (split_pos s).le hw) _

end Early

end Qatlib.Papers.AdiabPower02.MainResults.Physical
