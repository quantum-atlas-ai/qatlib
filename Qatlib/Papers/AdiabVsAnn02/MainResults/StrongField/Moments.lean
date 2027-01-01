/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform truncated moment bounds for the ordinary test amplitudes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- First moment including a unit shift at the zero level. -/
def moment₁ (n : ℕ) (x : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ((j:ℝ)+1)*(x j)^2

/-- Second moment with the same unit shift. -/
def moment₂ (n : ℕ) (x : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), ((j:ℝ)+1)^2*(x j)^2

/-- The shifted first moment is at least the total mass. -/
theorem mass_le_moment (n : ℕ) (x : ℕ → ℝ) : mass n x ≤ moment₁ n x :=
  sum_le_sum fun j _ => le_mul_of_one_le_left (sq_nonneg _) (by simp)

namespace Frame
variable (F : Frame d s)

private theorem two (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    (∑ j ∈ range (n+1), w j*(F.trialX j)^2) ≤
      w 0+F.ρ*(∑ j ∈ range (n+1), w (j+2)*(F.trialX j)^2) := by
  have h₁ : (∑ j ∈ range (n+1), w j*(F.trialX j)^2) ≤
      ∑ j ∈ range (n+3), w j*(F.trialX j)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
      mul_nonneg (hw j) (sq_nonneg _)
  refine h₁.trans ?_
  rw [sum_range_succ',sum_range_succ',F.trial_start,F.trial_first,one_pow,mul_one,
    zero_pow (by decide),mul_zero,add_zero,add_comm,mul_sum]
  refine add_le_add_right ?_ _
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm F.ρ]
  exact mul_le_mul_of_nonneg_left (F.trial_sq j) (hw _)

private theorem solve {a b : ℝ} (ha : 0 ≤ a) (hi : a ≤ b+F.ρ*a) :
    a ≤ budget d*b := by
  have h₁ := mul_le_mul_of_nonneg_right F.contraction ha
  have h₂ := mul_le_mul_of_nonneg_left hi (budget_pos F.strong).le
  linarith only [h₁,h₂]

/-- Geometric contraction gives a uniform bound for the total norm. -/
theorem trial_mass (n : ℕ) : mass n F.trialX ≤ budget d := by
  have h := F.two (fun _ => 1) (fun _ => zero_le_one) n
  simp only [one_mul] at h
  exact (F.solve (mass_nonneg n _) h).trans_eq (mul_one _)

/-- First moment estimate used in the second-moment recurrence. -/
theorem first_bound (n : ℕ) : moment₁ n F.trialX ≤ budget d*(1+2*budget d) := by
  have h := F.two (fun i => (i:ℝ)+1) (fun i => by positivity) n
  have hu : (∑ i ∈ range (n+1), (((i+2:ℕ):ℝ)+1)*(F.trialX i)^2) =
      moment₁ n F.trialX+2*mass n F.trialX := by
    rw [moment₁,mass,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [hu,Nat.cast_zero,zero_add] at h
  apply F.solve ((mass_nonneg n _).trans (mass_le_moment n _))
  have h₁ := (mul_le_of_le_one_left (mass_nonneg n F.trialX) F.ρ_le).trans (F.trial_mass n)
  unfold moment₁ at h ⊢
  linarith only [h,h₁]

/-- Uniform bound chosen from the fixed multiplier. -/
def momentBound (d : ℝ) := budget d*(1+4*budget d*(1+2*budget d)+4*budget d)

/-- Second moments of every truncation are bounded uniformly. -/
theorem second_bound (n : ℕ) : moment₂ n F.trialX ≤ momentBound d := by
  have h := F.two (fun i => ((i:ℝ)+1)^2) (fun i => sq_nonneg _) n
  have hu : (∑ i ∈ range (n+1), (((i+2:ℕ):ℝ)+1)^2*(F.trialX i)^2) =
      moment₂ n F.trialX+4*moment₁ n F.trialX+4*mass n F.trialX := by
    rw [moment₂,moment₁,mass,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [hu,Nat.cast_zero,zero_add,one_pow] at h
  unfold momentBound
  apply F.solve (sum_nonneg fun _ _ => by positivity)
  have h₁ := (mul_le_of_le_one_left (mass_nonneg n F.trialX) F.ρ_le).trans (F.trial_mass n)
  have h₂ := (mul_le_of_le_one_left ((mass_nonneg n _).trans (mass_le_moment n F.trialX))
    F.ρ_le).trans (F.first_bound n)
  unfold moment₂ at h
  linarith only [h,h₁,h₂]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
