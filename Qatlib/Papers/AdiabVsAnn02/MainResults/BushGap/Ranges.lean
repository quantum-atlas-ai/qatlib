/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Energy
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearIsolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm bounds for the actual positive bush Hamiltonians

The root term contributes at most its strength and the ordinary bits at
most n. These bounds control both a moment of the problem observable and
the physical speed of a normalized Schrödinger trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open LinearEvolution
open scoped Matrix.Norms.L2Operator

/-- Total probability splits over the two root labels. -/
theorem branch_mass (v : Site n → ℝ) :
    Inertia.mass (branch v 0) + Inertia.mass (branch v 1) = ∑ z, v z^2 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

/-- For a unit vector the root penalty contributes at most its
physical coefficient. -/
theorem root_upper (hd : 0 ≤ d) {v : Site n → ℝ} (hv : ∑ z, v z^2 = 1) :
    strength n d / 2 * (∑ i, (v (0,i)-v (1,i))^2) ≤ strength n d := by
  have hh : (∑ i, (v (0,i)-v (1,i))^2) ≤ 2 := by
    calc
      _ ≤ ∑ i, 2*((v (0,i))^2+(v (1,i))^2) := by
        refine sum_le_sum fun i _ => ?_
        linarith [sq_nonneg (v (0,i)+v (1,i))]
      _ = 2 := by
        rw [← mul_sum,sum_add_distrib]
        rw [Fintype.sum_prod_type,Fin.sum_univ_two] at hv
        rw [hv,mul_one]
  exact (mul_le_mul_of_nonneg_left hh (by unfold strength; positivity :
    0 ≤ strength n d/2)).trans_eq (by ring)

/-- The driver spectrum lies between zero and the total field. -/
theorem driver_range (hd : 0 ≤ d) (v : Site n → ℝ) (hv : ∑ z, v z^2 = 1) :
    mean v (bushH0Lam n d) ∈ Set.Icc 0 (strength n d+n) := by
  refine ⟨driver_nonneg hd _,?_⟩
  rw [driver_mean]
  have h := congrArg (fun x => (n:ℝ)*x) ((branch_mass v).trans hv)
  linarith only [h,root_upper hd hv,(leaf_range (branch v 0)).2,(leaf_range (branch v 1)).2]

/-- On a unit vector, the exact diagonal problem energy is at most n. -/
theorem problem_range (hn : 1 ≤ n) (v : Site n → ℝ) (hv : ∑ z, v z^2 = 1) :
    mean v (bushHP n) ∈ Set.Icc (0:ℝ) n := by
  rw [cost_mean]
  refine ⟨sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (price_nonneg z),?_⟩
  refine (sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (price_le hn z)
    (sq_nonneg (v z)))).trans_eq ?_
  rw [← sum_mul,hv,one_mul]

/-- Norm bound for the root-modified driver on complex states. -/
theorem driver_norm (hd : 0 ≤ d) (hu : strength n d ≤ n) :
    ‖lift (bushH0Lam n d)‖ ≤ 2*n := by
  have hh : 0 ≤ strength n d + n := by unfold strength; positivity
  exact (norm_bound (bushH0Lam_isHermitian n d) hh (driver_range hd)).trans (by linarith)

/-- Norm bound for the true Schrödinger generator before multiplication
by the physical duration. -/
theorem path_norm (hn : 1 ≤ n) (hd : 0 ≤ d) (hu : strength n d ≤ n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : ‖lift (bushHLam n d s)‖ ≤ 2*n := by
  apply norm_bound (bushHLam_isHermitian n d s) (by positivity)
  intro v hv
  refine ⟨energy_nonneg hd hs _,?_⟩
  rw [bushHLam,mean_add,mean_smul,mean_smul]
  have h₀ := (driver_range hd v hv).2.trans (show strength n d + n ≤ 2*n by linarith)
  have h₁ := (problem_range hn v hv).2.trans (show (n:ℝ) ≤ 2*n by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h₁ hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
