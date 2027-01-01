/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Polarization
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Longitudinal moments in Eqs. (22c)–(22e)

The identities for the finite reduced matrices give both the leading
terms and their lower-order corrections, with no large-n assumption.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real

/-- The exact expectation of the longitudinal component. -/
theorem longitudinal (n : ℕ) (θ : ℝ) :
    mean (state n θ) (spinZ n) = (n:ℝ)/2 * cos θ := by
  rw [spinZ,mean_diag]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,normalized,weight_mean,prob_cos]
  ring

private theorem power (n k : ℕ) (θ : ℝ) :
    mean (state n θ) ((spinZ n)^k) =
      ∑ w ∈ range (n+1), mass n (prob θ) w * ((n:ℝ)/2-w)^k := by
  rw [spinZ,diagonal_pow]
  exact layer_average n θ (fun w => ((n:ℝ)/2-w)^k)

/-- The second moment has the order-n correction n sin²(θ)/4. -/
theorem longitudinal_square (n : ℕ) (θ : ℝ) :
    mean (state n θ) ((spinZ n)^2) =
      ((n:ℝ)/2 * cos θ)^2 + n/4 * (1-cos θ ^ 2) := by
  let p := prob θ
  have he (w : ℕ) :
      mass n p w * ((n:ℝ)/2-w)^2 =
        ((n:ℝ)/2)^2 * mass n p w + (1-(n:ℝ)) * (mass n p w * w) +
        mass n p w * (w*((w:ℝ)-1)) := by ring
  rw [power]
  dsimp [p] at he
  simp only [he,sum_add_distrib,← mul_sum,total,first,second]
  rw [prob_cos]
  ring

/-- The exact third moment includes the distinct-site term and
all contributions with repeated indices. -/
theorem longitudinal_cube (n : ℕ) (θ : ℝ) :
    mean (state n θ) ((spinZ n)^3) =
      ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*cos θ ^ 3 + (3*(n:ℝ)^2-2*n)*cos θ)/8 := by
  let a := (n:ℝ)/2
  let p := prob θ
  have he (w : ℕ) :
      mass n p w * ((n:ℝ)/2-w)^3 =
        a^3 * mass n p w + (-3*a^2+3*a-1) * (mass n p w * w) +
        (3*a-3) * (mass n p w * (w*((w:ℝ)-1))) -
        mass n p w * (w*(((w:ℝ)-1)*((w:ℝ)-2))) := by unfold a; ring
  rw [power]
  dsimp [p] at he
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,total,first,second,third]
  unfold a
  rw [prob_cos]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
