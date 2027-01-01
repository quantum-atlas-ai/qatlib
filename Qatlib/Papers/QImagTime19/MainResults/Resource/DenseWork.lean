/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.GateBudget
public import Qatlib.Papers.QImagTime19.MainResults.PauliWords
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Sizes of the local QITE linear systems

Count slots in a dense elimination sweep, one for each pivot, row
and coefficient column. This is the cubic comparison made just after
Equation (21). It omits the right-hand side, pivot selection, arithmetic
precision and any inference about numerical conditioning. It is distinct
from the number of moments sufficient to reconstruct the Gram entries
and from the cost of executing the selected gates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.DenseWork

open PauliWords Filter
open scoped Topology

/-- Index set for a sweep of the dense coefficient array. -/
abbrev Slots (I : Type) := I × I × I

theorem slots (I : Type) [Fintype I] :
    Fintype.card (Slots I) = Fintype.card I ^ 3 := by
  simp only [Slots, Fintype.card_prod]
  ring

/-- Full Pauli coefficient sweep on q qubits. -/
theorem full (q : ℕ) : Fintype.card (Slots (Word q)) = 64 ^ q := by
  rw [slots, show Fintype.card (Word q) = 4^q by simp [Word], ← pow_mul, mul_comm q, pow_mul]
  rfl

/-- The active real block has precisely these coefficient slots. -/
theorem reduced (q : ℕ) :
    Fintype.card (Slots ↥(active q)) = (2^q * (2^q - 1) / 2)^3 := by
  rw [slots, Fintype.card_coe, count]

/-- The dense leading comparison is at most one eighth at each size. -/
theorem eighth (q : ℕ) :
    8 * Fintype.card (Slots ↥(active q)) ≤ Fintype.card (Slots (Word q)) := by
  have h : 2 * (active q).card ≤ 4 ^ q := by
    exact (Nat.le_add_right _ _).trans_eq (balance q)
  rw [slots, slots, Fintype.card_coe, show Fintype.card (Word q) = 4^q by simp [Word]]
  simpa only [mul_pow, show (2:ℕ)^3 = 8 by decide] using Nat.pow_le_pow_left h 3

/-- The exact finite-size ratio in the dense model. -/
theorem fraction (q : ℕ) :
    (Fintype.card (Slots ↥(active q)) : ℝ) / Fintype.card (Slots (Word q)) =
      ((1 - (1/2 : ℝ)^q) / 2)^3 := by
  have h : (2 : ℝ) * (active q).card + 2^q = 4^q := by exact_mod_cast balance q
  have hh : (1/2 : ℝ)^q * 4^q = 2^q := by rw [← mul_pow]; norm_num
  have he : ((active q).card : ℝ) / 4^q = (1 - (1/2 : ℝ)^q)/2 := by
    rw [div_eq_div_iff (by positivity : (4:ℝ)^q ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    linarith
  rw [slots, slots, Fintype.card_coe, show Fintype.card (Word q) = 4^q by simp [Word]]
  push_cast
  rw [← div_pow, he]

/-- The finite ratios converge to one eighth. -/
theorem limiting_fraction :
    Tendsto (fun q => (Fintype.card (Slots ↥(active q)) : ℝ) /
      Fintype.card (Slots (Word q))) atTop (𝓝 (1/8 : ℝ)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub ht).div_const 2).pow 3
  simp_rw [fraction]
  norm_num at h
  exact h

/-- The gate budget for known updates fits a single exponential. -/
theorem native (q : ℕ) : gateBudget q ≤ 768 * 32^q := by
  calc
    _ ≤ 768 * (2 ^ q)^3 * 4^q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self 3))
    _ = _ := by
      rw [← pow_mul, mul_comm q, pow_mul, mul_assoc, ← mul_pow]
      rfl

/-- Joint upper bound on the three counts. The moment term is an
exact table size, the cubic term is an array size, and the gate
term bounds one execution of a known update. -/
theorem total (q : ℕ) :
    4^q + Fintype.card (Slots (Word q)) + gateBudget q ≤ 770 * 64^q := by
  rw [full]
  have h := (native q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 32 ≤ 64) q))
  have h' := Nat.pow_le_pow_left (by decide : 4 ≤ 64) q
  omega

end Qatlib.Papers.QImagTime19.MainResults.Resource.DenseWork
