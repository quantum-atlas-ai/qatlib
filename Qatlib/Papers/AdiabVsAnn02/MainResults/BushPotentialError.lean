/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-size correction to the two-angle potential

Equation (46) of arXiv:quant-ph/0201031v1 has a first-order correction
in 1/n. The extra incidence on the root in Eq. (42) and the root
penalty in Eq. (41) contribute separately. This calculation concerns
the expectation in the given state, not a ground-state approximation.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Real
variable {n : ℕ} {s : ℝ}

/-- Difference of the scaled finite Hamiltonian expectation and
the symmetric function in Eq. (45). -/
def bushDifference (n : ℕ) (α θ s : ℝ) :=
  2/(n:ℝ) * mean (joint n α θ) (bushH n s) - bushPotential α θ s

/-- Exact replacement for the error term in Eq. (46). -/
theorem bush_difference (hn : 0 < n) (α θ s : ℝ) :
    bushDifference n α θ s = ((1-s)*(1-sin α)+2*s*sin (α/2)^2)/n := by
  rw [bushDifference,bushH,mean_add,mean_smul,mean_smul,bush_problem,bush_initial,bushPotential]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- A uniform finite bound for every angle and interpolation parameter. -/
theorem bush_bound (hn : 0 < n) (α θ : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    bushDifference n α θ s ∈ Set.Icc (0:ℝ) (2/(n:ℝ)) := by
  rw [bush_difference hn]
  have h₀ := hs.1
  have h₁ := sub_nonneg.mpr hs.2
  have ha := sub_nonneg.mpr (sin_le_one α)
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  have hb : 1-sin α ≤ 2 := by linarith [neg_one_le_sin α]
  have hc : sin (α/2)^2 ≤ 1 := by linarith [sin_sq_add_cos_sq (α/2),sq_nonneg (cos (α/2))]
  linarith [mul_le_mul_of_nonneg_left hb h₁,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*s)]

/-- With the root fixed to zero and the problem Hamiltonian selected,
the finite error attains the upper bound exactly. -/
theorem bush_endpoint (hn : 0 < n) (θ : ℝ) : bushDifference n π θ 1 = 2/(n:ℝ) := by
  rw [bush_difference hn]
  simp

/-- Any proposed constant multiplying the printed 1/n² error fails
beyond any prescribed cutoff, at the same two fixed angles. -/
theorem quadratic_impossible (C : ℝ) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ C/(n:ℝ)^2 < |bushDifference n π 0 1| := by
  obtain ⟨j,hj⟩ := exists_nat_gt C
  let n := K+j+1
  have hn : 0 < n := by unfold n; omega
  have ht : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by unfold n; omega)
  refine ⟨n,by unfold n; omega,?_⟩
  rw [bush_endpoint hn,abs_of_pos (by positivity : (0:ℝ) < 2/(n:ℝ))]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
