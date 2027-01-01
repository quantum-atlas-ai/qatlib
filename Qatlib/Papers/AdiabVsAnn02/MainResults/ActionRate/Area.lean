/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.PeakProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pairwise expansion of the spectral deficit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {ι : Type} [Fintype ι] {u v : ι → ℝ}

/-- Lagrange's identity in the form needed both for the canonical path
estimate and for the trial vector at a freely chosen cut. -/
theorem minors (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1) :
    ∑ i, ∑ j, (v i*u j-u i*v j)^2 = 2*(1-(u ⬝ᵥ v)^2) := by
  have he (i j) : (v i*u j-u i*v j)^2 =
      (v i)^2*(u j)^2-2*(u i*v i)*(u j*v j)+(u i)^2*(v j)^2 := by ring
  have h₁ (i) : ∑ j, (v i*u j-u i*v j)^2 =
      (v i)^2-2*(u i*v i)*(u ⬝ᵥ v)+(u i)^2 := by
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hu,hv,mul_one,dotProduct]
  simp only [h₁,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hu,hv,dotProduct]
  ring

/-- Each two-by-two minor contributes at most twice the spectral deficit. -/
theorem minor_bound (hu : ∑ i, (u i)^2 = 1) (hv : ∑ i, (v i)^2 = 1) (i j : ι) :
    (v i*u j-u i*v j)^2 ≤ 2*(1-(u ⬝ᵥ v)^2) := by
  rw [← minors hu hv]
  have hh (k : ι) : 0 ≤ ∑ j, (v k*u j-u k*v j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  exact (single_le_sum (f := fun l => (v i*u l-u i*v l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (single_le_sum (fun k _ => hh k) (mem_univ i))

/-- A bound for all adjacent increments telescopes over any subinterval. -/
theorem telescope {a r : ℝ} (z : ℕ → ℝ) (hr : 0 ≤ r)
    (hij : i ≤ j) (hj : j ≤ n)
    (h : ∀ k, i ≤ k → k < j → (a*(z k-z (k+1)))^2 ≤ r) :
    (a*(z i-z j))^2 ≤ (n:ℝ)^2*r := by
  have ht (k) (hk : k ≤ j) (hk' : i ≤ k) : |a*(z i-z k)| ≤ (k:ℝ)*√r := by
    induction k, hk' using Nat.le_induction with
    | base => simp only [sub_self,mul_zero,abs_zero]; positivity
    | succ l hl ih =>
      have he : a*(z i-z (l+1)) = a*(z i-z l)+a*(z l-z (l+1)) := by ring
      rw [he,Nat.cast_succ]
      refine (abs_add_le _ _).trans ((add_le_add (ih (by omega)) (abs_le_sqrt (h l hl hk))).trans_eq ?_)
      ring
  have hv := (ht j le_rfl hij).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sqrt_nonneg _))
  simpa only [sq_abs,mul_pow,sq_sqrt hr] using pow_le_pow_left₀ (abs_nonneg _) hv 2

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
