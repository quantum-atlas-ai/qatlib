/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingKinetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear energy estimates for states supported on one side

With the same finite normalization of the two endpoint energies,
the row comparison and the pointwise potential estimates give a
separation between left and right states at low energy.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Finset Matrix Coherent Tunneling
variable {n : ℕ} {v : Fin (n+1) → ℝ}

/-- Scaled initial energy. -/
def kinetic (v : Fin (n+1) → ℝ) := scale n * mean v (spinH0 n)

/-- Scaled expectation of the final cost for q = 3. -/
def problem (v : Fin (n+1) → ℝ) := scale n * mean v (symHP 3 n)

/-- Scaled expectation at interpolation parameter s. -/
def energy (v : Fin (n+1) → ℝ) (s : ℝ) := scale n * mean v (symH 3 n s)

/-- The scaled energy remains affine along the physical path. -/
theorem affine (v : Fin (n+1) → ℝ) (s : ℝ) :
    energy v s = (1-s)*kinetic v + s*problem v := by
  rw [energy,symH,mean_add,mean_smul,mean_smul,kinetic,problem]
  ring

/-- Exact average of the scaled diagonal cost. -/
theorem problem_mean (v : Fin (n+1) → ℝ) :
    problem v = ∑ i, (v i)^2 * problemLayer n i.val := by
  rw [problem,symHP,mean_diag,mul_sum]
  exact sum_congr rfl fun i _ => by rw [problemLayer]; ring

private theorem row_scale (hn : 0 < n) (w : ℕ) :
    kineticLayer n w = scale n * (Nat.choose (n-1) 2:ℝ) *
      ((n:ℝ)/2-n*radius n w) := by
  rw [kineticLayer,factor,scale,Nat.cast_choose_two ℝ,Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

/-- The expected kinetic comparison is a lower bound on the
quadratic form of the exact finite driver. -/
theorem kinetic_bound (hn : 0 < n) (v : Fin (n+1) → ℝ) :
    ∑ i, (v i)^2 * kineticLayer n i.val ≤ kinetic v := by
  have ho : mean v 1 = ∑ i, (v i)^2 := by simp only [mean,one_mulVec,sq]
  let a := scale n * (Nat.choose (n-1) 2:ℝ)
  have ha : 0 ≤ a := by unfold a scale; positivity
  have he (i : Fin (n+1)) : (v i)^2 * kineticLayer n i.val =
      a * ((v i)^2 * ((n:ℝ)/2) - (v i)^2 * (n*radius n i.val)) := by
    rw [row_scale hn]
    unfold a
    ring
  simp only [he,← mul_sum,sum_sub_distrib,← sum_mul]
  rw [kinetic,spinH0,mean_smul,unitDriver,sub_eq_add_neg _ (spinSx n),← neg_one_smul ℝ (spinSx n),
    mean_add,mean_smul,mean_smul,ho,← mul_assoc (scale n)]
  apply mul_le_mul_of_nonneg_left _ ha
  linarith only [spin_bound v]

private theorem average_lower {f : Fin (n+1) → ℝ} {a : ℝ} (hv : ∑ i, (v i)^2 = 1)
    (h : ∀ i, v i ≠ 0 → a ≤ f i) : a ≤ ∑ i, (v i)^2 * f i := by
  calc
    _ = ∑ i, (v i)^2*a := by rw [← sum_mul,hv,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

/-- Any normalized vector supported at and below the cut obeys both
the kinetic bound and the supporting linear inequality. -/
theorem left_average (hn : 1000000 ≤ n) (hv : ∑ i, (v i)^2 = 1)
    (hl : ∀ i, cut n < i.val → v i = 0) :
    3/1000 ≤ kinetic v ∧ 93/50 ≤ 13/10*kinetic v + 17/20*problem v ∧ 0 ≤ problem v := by
  have hk := kinetic_bound (by omega : 0 < n) v
  have he (i : Fin (n+1)) (hi : v i ≠ 0) := left_layer hn (Nat.le_of_lt_succ i.isLt)
    (le_of_not_gt (fun h => hi (hl i h)))
  refine ⟨(average_lower hv (f := fun i => kineticLayer n i.val)
    (fun i hi => (he i hi).1)).trans hk,?_,?_⟩
  · have h := average_lower hv (f := fun i =>
      13/10*kineticLayer n i.val+17/20*problemLayer n i.val)
      (fun i hi => (he i hi).2)
    have ha (i : Fin (n+1)) :
        (v i)^2*(13/10*kineticLayer n i.val+17/20*problemLayer n i.val) =
        13/10*((v i)^2*kineticLayer n i.val)+17/20*((v i)^2*problemLayer n i.val) := by ring
    simp only [ha,sum_add_distrib,← mul_sum] at h
    rw [Tracking.problem_mean]
    linarith only [h,hk]
  · rw [Tracking.problem_mean]
    exact average_lower hv (fun i _ => (problem_bounds hn (Nat.le_of_lt_succ i.isLt)).1)

/-- At weights strictly above the cut the final cost has a uniform
lower bound while a coarse lower bound suffices for the driver. -/
theorem right_average (hn : 1000000 ≤ n) (hv : ∑ i, (v i)^2 = 1)
    (hr : ∀ i, i.val ≤ cut n → v i = 0) : -2 ≤ kinetic v ∧ 33/25 ≤ problem v := by
  rw [Tracking.problem_mean]
  exact ⟨(average_lower hv (f := fun i => kineticLayer n i.val)
    (fun i _ => kinetic_floor hn _)).trans (kinetic_bound (by omega) _),
    average_lower hv (fun i hi => right_layer hn (Nat.le_of_lt_succ i.isLt)
      (lt_of_not_ge (fun h => hi (hr i h))))⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
