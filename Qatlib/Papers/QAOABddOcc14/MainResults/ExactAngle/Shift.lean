/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Harmonics
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Compare
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Preserving the sign while exposing a constant frequency

Multiplication by 4 + 2 cos(k θ) is strictly positive. If the constant
coefficient vanishes, a chosen nonzero coefficient k becomes the new
constant term. All weights remain integers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Real

variable {d : ℕ}

/-- Three signed-frequency copies per original frequency. -/
abbrev Block (d : ℕ) := Fin (d+1) × Fin 3

/-- The frequency after multiplication by 4 + 2 cos(k θ). -/
def shifted (k : Fin (d+1)) (z : Block d) : ℕ :=
  if z.2 = 0 then z.1.val else if z.2 = 1 then z.1.val + k.val
  else ((z.1.val : ℤ) - (k.val : ℤ)).natAbs

/-- The weights for the three terms. -/
def weights (a : Fin (d+1) → ℤ) (z : Block d) : ℤ :=
  if z.2 = 0 then 4 * a z.1 else a z.1

/-- No new frequency exceeds twice the input degree. -/
theorem shift_degree (k : Fin (d+1)) (z : Block d) : shifted k z ≤ 2*d := by
  unfold shifted
  split_ifs <;> omega

/-- This transform multiplies the total absolute coefficient mass by six. -/
theorem shift_mass (a : Fin (d+1) → ℤ) : mass (weights a) = 6 * mass a := by
  rw [mass, Fintype.sum_prod_type, mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp [weights, Int.natAbs_mul]
  omega

/-- Exact product identity with multiplicities, even at frequency zero. -/
theorem shift_value (θ : ℝ) (k : Fin (d+1)) (a : Fin (d+1) → ℤ) :
    cosineSum θ (shifted k) (weights a) =
      (4 + 2 * cos (k.val * θ)) * cosineSum θ Fin.val a := by
  rw [cosineSum, Fintype.sum_prod_type, cosineSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [weights, shifted, ite_true, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false, cosine_abs]
  push_cast
  rw [add_mul (i.val : ℝ), sub_mul (i.val : ℝ), cos_add, cos_sub]
  ring

private theorem subtract_zero (i k : Fin (d+1)) :
    ((i.val : ℤ) - (k.val : ℤ)).natAbs = 0 ↔ i = k := by omega

private theorem add_zero (i k : Fin (d+1)) : i.val + k.val = 0 ↔ i = 0 ∧ k = 0 := by
  rw [show i = 0 ↔ i.val = 0 from Fin.ext_iff, show k = 0 ↔ k.val = 0 from Fin.ext_iff]
  omega

/-- The shifted constant term explicitly records the chosen coefficient. -/
theorem shift_constant (k : Fin (d+1)) (a : Fin (d+1) → ℤ) :
    constant (shifted k) (weights a) = 4*a 0 + (if k = 0 then a 0 else 0) + a k := by
  rw [constant, Fintype.sum_prod_type]
  have e (i : Fin (d+1)) :
      (∑ r : Fin 3, if shifted k (i,r) = 0 then weights a (i,r) else 0) =
        (if i = 0 then 4*a i else 0) +
        (if i = 0 then (if k = 0 then a i else 0) else 0) +
        (if i = k then a i else 0) := by
    rw [Fin.sum_univ_three]
    simp only [weights, shifted, ite_true, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
      subtract_zero, add_zero, show i.val = 0 ↔ i = 0 from (show i = 0 ↔ i.val = 0 from Fin.ext_iff).symm]
    split_ifs <;> simp_all
  simp only [e, Finset.sum_add_distrib]
  simp

/-- Use frequency zero if it is already present. Otherwise the first
nonzero coefficient supplies the pivot. -/
def pivot (a : Fin (d+1) → ℤ) : Fin (d+1) :=
  let s := Finset.univ.filter fun i => a i ≠ 0
  if h : s.Nonempty then s.min' h else 0

/-- The only case not requiring comparison is the identically zero list. -/
theorem pivot_nonzero (a : Fin (d+1) → ℤ) (ha : ∃ i, a i ≠ 0) :
    constant (shifted (pivot a)) (weights a) ≠ 0 := by
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using ha
  have hp : pivot a = s.min' hs := by simp only [pivot, s, dite_eq_left hs]
  have h₀ := (Finset.mem_filter.mp (s.min'_mem hs)).2
  rw [shift_constant,hp]
  by_cases hz : a 0 = 0
  · simpa [hz] using h₀
  have hk : s.min' hs = 0 := le_antisymm
    (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)) (Fin.zero_le _)
  rw [hk, ite_eq_left rfl]
  omega

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
