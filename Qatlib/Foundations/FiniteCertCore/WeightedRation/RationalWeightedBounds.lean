/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat.Lemmas

/-! Bounds for finite rational weighted sums.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCertCore.WeightedRation

@[expose] public section

/-- Integrate rational residuals against the listed atom masses. -/
def weighted (cells : List (Rat × Rat)) : Rat :=
  (cells.map (fun cell => cell.1 * cell.2)).sum

/-- Add the masses of the folded atoms. -/
def mass (cells : List (Rat × Rat)) : Rat :=
  (cells.map Prod.fst).sum

/-- Pointwise signed bounds pass to a finite list of nonnegative weights. -/
theorem weighted_mem_scaled_interval (cells : List (Rat × Rat)) (r : Rat)
    (h : ∀ c ∈ cells, 0 ≤ c.1 ∧ -r ≤ c.2 ∧ c.2 ≤ r) :
    mass cells * (-r) ≤ weighted cells ∧ weighted cells ≤ mass cells * r := by
  induction cells with
  | nil => simp [mass, weighted, Rat.zero_mul]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih fun x hx => h x (by simp [hx])
    have hlow := Rat.mul_le_mul_of_nonneg_left hc.2.1 hc.1
    have hupp := Rat.mul_le_mul_of_nonneg_left hc.2.2 hc.1
    simp only [mass, weighted, List.map_cons, List.sum_cons] at *
    rw [Rat.add_mul, Rat.add_mul]
    constructor
    · exact Rat.le_trans (Rat.add_le_add_right.mpr hlow) (Rat.add_le_add_left.mpr ht.1)
    · exact Rat.le_trans (Rat.add_le_add_right.mpr hupp) (Rat.add_le_add_left.mpr ht.2)

/-- A common upper bound on the entries passes to the nonnegative weighted sum. -/
theorem weighted_le_mass_mul (pairs : List (Rat × Rat)) (bound : Rat)
    (sector : ∀ p ∈ pairs, 0 ≤ p.1 ∧ p.2 ≤ bound) :
    weighted pairs ≤ mass pairs * bound := by
  induction pairs with
  | nil => simp [weighted, mass, Rat.zero_mul]
  | cons p tail ih =>
    have hp := sector p (by simp)
    have ht := ih (fun x hx => sector x (by simp [hx]))
    have hhead := Rat.mul_le_mul_of_nonneg_left hp.2 hp.1
    simp only [weighted, mass, List.map_cons, List.sum_cons] at *
    rw [Rat.add_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hhead) (Rat.add_le_add_left.mpr ht)

end
end Qatlib.Foundations.FiniteCertCore.WeightedRation
