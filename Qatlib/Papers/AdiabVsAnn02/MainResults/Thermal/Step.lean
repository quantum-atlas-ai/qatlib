/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Layers
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerExcursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite-size directional probabilities for an actual uniform bit proposal

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing Annealing.Barrier

/-- The finite positive-temperature bath for the scaled temperature a. -/
def thermostat (ha : 0 < a) (n : ℕ) : Bath :=
  .finite ((bath a n)⁻¹) (by unfold bath;positivity)

/-- Change of cost for a rightward step, divided by temperature. -/
def rise (a : ℝ) (n i : ℕ) :=
  (cost13 3 n (i+1)-cost13 3 n i)/bath a n

/-- Probability of increasing the Hamming weight by one. -/
def rightProb (a : ℝ) (n i : ℕ) :=
  (1-fraction n i)*min 1 (exp (-rise a n i))

/-- Probability of decreasing the Hamming weight by one. -/
def leftProb (a : ℝ) (n i : ℕ) :=
  fraction n i*min 1 (exp (rise a n (i-1)))

/-- An actual string transition evaluated on the destination layer. -/
def move (ha : 0 < a) (z : Bits n) (j : ℕ) :=
  uniformStep (cost13 3 n) (thermostat ha n) (mark j) z

/-- The event under a real uniformly proposed bit gives the right-hand
formula, including the possibility of rejection. -/
theorem move_up (ha : 0 < a) (z : Bits n) (hi : hammingWeight z = i)
    (hn : 0 < n) : move ha z (i+1) = rightProb a n i := by
  let f (w : ℕ) : ℝ := if w=i+1 then 1 else 0
  have ho : i-1 ≠ i+1 := by omega
  change uniformStep (cost13 3 n) _ (lift f) z = _
  rw [projection,hi,projected]
  simp only [f,propose,ho,ite_false,show i ≠ i+1 by omega,
    mul_zero,add_zero,zero_add,ite_true,mul_one,thermostat,Bath.accept,twoLevelAcceptance_eq]
  have h : -(bath a n)⁻¹*(cost13 3 n (i+1)-cost13 3 n i) = -rise a n i := by
    rw [rise,div_eq_mul_inv,neg_mul,mul_comm]
  rw [h,rightProb,fraction]
  field_simp

/-- A move left has the acceptance exponent of the preceding edge. -/
theorem move_down (ha : 0 < a) (z : Bits n) (hi : hammingWeight z = i)
    (hp : 0 < i) : move ha z (i-1) = leftProb a n i := by
  let f (w : ℕ) : ℝ := if w=i-1 then 1 else 0
  have ho : i+1 ≠ i-1 := by omega
  have he : i ≠ i-1 := by omega
  change uniformStep (cost13 3 n) _ (lift f) z = _
  rw [projection,hi,projected]
  simp only [f,propose,ho,he,ite_false,mul_zero,add_zero,ite_true,mul_one,thermostat,
    Bath.accept,twoLevelAcceptance_eq]
  have h : -(bath a n)⁻¹*(cost13 3 n (i-1)-cost13 3 n i) = rise a n (i-1) := by
    rw [rise,Nat.sub_add_cancel hp,div_eq_mul_inv]
    ring
  rw [h,leftProb,fraction]
  ring

/-- Every physical layer is represented by an actual bit string. -/
theorem exists_string (hi : i ≤ n) : ∃ z : Bits n, hammingWeight z = i := by
  by_contra! h
  have ht := Barrier.size_pos hi
  simp [Barrier.size,mark,h] at ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
