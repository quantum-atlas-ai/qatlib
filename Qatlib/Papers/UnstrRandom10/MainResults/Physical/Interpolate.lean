/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TrialEnergy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform transfer from the comparison point to the entire interval

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- The Rayleigh principle gives the chord inequality (8). -/
theorem chord (π : Equiv.Perm (Bits n)) {r s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (h : a*s+b*t = r) :
    a*energy π s + b*energy π t ≤ energy π r := by
  let x := ground (field_hermitian (cost π) r)
  have bound (u : ℝ) : energy π u ≤ qform (model π u) x := by
    simpa only [x,ground_unit,mul_one] using! trial (field_hermitian (cost π) u) x
  refine (add_le_add (mul_le_mul_of_nonneg_left (bound s) ha)
    (mul_le_mul_of_nonneg_left (bound t) hb)).trans_eq ?_
  change _ = bottom (cost π) r
  rw [← ground_form]
  change _ = qform (field (cost π) r) x
  simp only [model,affine_form]
  have he : a*(1-s)+b*(1-t) = 1-r := by linarith
  linear_combination he * qform (kinetic n) x + h * qform (diagonal (cost π)) x

/-- A single lower bound at a point to the right of the midpoint
controls all times. This form also avoids dividing by 1−t at the endpoint. -/
theorem transfer_lower (π : Equiv.Perm (Bits n)) (ht : 1/2 ≤ t)
    (hs : s ∈ Icc (0:ℝ) 1) : min s (1-s) * energy π t ≤ t * energy π s := by
  let x := ground (field_hermitian (cost π) s)
  let b := min s (1-s)
  have hb : 0 ≤ b := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hc : 0 ≤ t := by linarith
  have h1 : b*(1-t) ≤ t*(1-s) := calc
    _ ≤ b*t := mul_le_mul_of_nonneg_left (by linarith) hb
    _ ≤ _ := by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc
  have h2 : b*t ≤ t*s := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc
  have he : energy π t ≤ qform (field (cost π) t) x := by
    simpa only [x,ground_unit,mul_one] using! trial (field_hermitian (cost π) t) x
  refine (mul_le_mul_of_nonneg_left he hb).trans ?_
  change _ ≤ t * bottom (cost π) s
  rw [← ground_form]
  change _ ≤ t * qform (field (cost π) s) x
  rw [affine_form,affine_form,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (kinetic_bound x).1)
    (mul_le_mul_of_nonneg_right h2 (diagonal_bound (cost_range π) x).1)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
