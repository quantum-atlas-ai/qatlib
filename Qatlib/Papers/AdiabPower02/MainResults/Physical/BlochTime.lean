/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochEquation
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity in duration and the scalar shooting function

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

/-- Difference of the coordinates exchanged by time reflection. -/
def score (v : Curve) (s : ℝ) := v.x s - v.z s

/-- Change of the score is controlled by the Hilbert distance of the three
real components. -/
theorem score_change (u v : Curve) (s : ℝ) :
    |score u s - score v s| ≤ 2 * Real.sqrt (separation u v s) := by
  have hx := sq_nonneg (u.x s-v.x s)
  have hy := sq_nonneg (u.y s-v.y s)
  have hz := sq_nonneg (u.z s-v.z s)
  have h1 : |u.x s-v.x s| ≤ Real.sqrt (separation u v s) :=
    Real.abs_le_sqrt (by unfold separation; linarith)
  have h2 : |u.z s-v.z s| ≤ Real.sqrt (separation u v s) :=
    Real.abs_le_sqrt (by unfold separation; linarith)
  unfold score
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Changing duration is a controlled perturbation of the real equation. -/
theorem nearby (T a : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : Fits (physical a) T |a-T| s := by
  let v := physical a
  have hu : v.x s ^ 2 + v.y s ^ 2 + v.z s ^ 2 = 1 := sphere a (Ioo_subset_Icc_self hs)
  have hx : |v.x s| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.y s),sq_nonneg (v.z s)]
  have hy : |v.y s| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.x s),sq_nonneg (v.z s)]
  have hz : |v.z s| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.y s),sq_nonneg (v.x s)]
  have h₁ : |s*v.y s| ≤ 1 := by
    rw [abs_mul,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le hy).trans hs.2.le
  have h₂ : |(1-s)*v.z s-s*v.x s| ≤ 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hs.1,abs_of_pos (sub_pos.mpr hs.2)]
    linarith [mul_le_of_le_one_right (sub_pos.mpr hs.2).le hz,
      mul_le_of_le_one_right hs.1.le hx]
  have h₃ : |(1-s)*v.y s| ≤ 1 := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hs.2)]
    exact (mul_le_of_le_one_right (sub_pos.mpr hs.2).le hy).trans (by linarith [hs.1])
  have hb (x : ℝ) (h : |x| ≤ 1) : |(a-T)*x| ≤ |a-T| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  obtain ⟨dx,dy,dz⟩ := (equation a).2 s hs
  refine ⟨_,_,(a-T)*(-((1-s)*v.y s)),hb _ h₁,hb _ h₂,hb _ (by rw [abs_neg]; exact h₃),
    dx.congr_deriv ?_,dy.congr_deriv ?_,dz.congr_deriv ?_⟩ <;> unfold v <;> ring

/-- The shooting function uses the actual physical solution for every T. -/
def shoot (T : ℝ) := score (physical T) (1/2)

/-- Lipschitz continuity, with no differentiability assumption in the duration. -/
theorem continuous : Continuous shoot := by
  apply continuous_iff_continuousAt.mpr
  intro T
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε/4,by positivity,?_⟩
  intro a ha
  have hz : separation (physical a) (physical T) 0 = 0 := by
    simp [separation,(start a).1,(start a).2.1,(start a).2.2,
      (start T).1,(start T).2.1,(start T).2.2]
  have hc := Bloch.compare (equation a) (regular T) le_rfl
    (show (1/2:ℝ) ≤ 1 by norm_num) (by norm_num) (abs_nonneg (T-a))
    (fun t ht => nearby a T ⟨ht.1,by linarith [ht.2]⟩)
  rw [hz,Real.sqrt_zero,abs_sub_comm T a] at hc
  rw [Real.dist_eq] at ha ⊢
  exact (score_change _ _ _).trans_lt (by linarith)

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
