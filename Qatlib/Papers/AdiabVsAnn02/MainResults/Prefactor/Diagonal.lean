/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Location
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.LogRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first-order bound on the scaled diagonal at every layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- The exact finite field correction is of order one over n. -/
theorem factor_loss (hn : 0 < n) : 1-factor n ≤ 3/(n:ℝ) := by
  unfold factor
  field_simp
  linarith

/-- One can use the sharper diagonal estimate without the boundary
square root required by the kinetic term. -/
theorem cost_loss (q : ℕ) (hn : 0 < n) (hi : i ≤ n) :
    gSym q (position n i)-cost q n i ≤ 4*((q:ℝ)+2)/n := by
  have he : cost q n i = gSym q (position n i)-scale n*Multiplicity.correction q n i := by
    rw [cost,Multiplicity.scaled_identity _ hn,scaledCost,position,scale]
    field_simp
    ring
  have hp : 0 ≤ scale n := by unfold scale; positivity
  rw [he,sub_sub_cancel]
  apply (mul_le_mul_of_nonneg_left (Multiplicity.correction_bounds q hi).2 hp).trans_eq
  unfold scale
  field_simp
  ring

/-- Error coefficient for the full diagonal including the field. -/
def diagonalConstant (q : ℕ) := 6+4*((q:ℝ)+2)

/-- Scaled expectation of the ground state. -/
def level (q n : ℕ) (s : ℝ) (x : ℕ → ℝ) := E q (clip n x) s

/-- The diagonal plus the ground energy is within a uniform reciprocal
error of the continuum value, even at a boundary row. -/
theorem diagonal (h : Mode q n s x) (hn : 1000000 ≤ n) (hi : i ≤ n) :
    excess q n i s x+level q n s x ∈
      Set.Icc (ActionRate.onsite q s (position n i)-diagonalConstant q/n)
        (ActionRate.onsite q s (position n i)) := by
  have hp : 0 < n := by omega
  have hf := Tracking.factor_bounds hn
  have hc := (cost_bounds q hp hi).2
  have he := (mul_le_mul_of_nonneg_left (factor_loss hp)
    (show 0 ≤ 2*(1-s) by linarith only [h.time.2])).trans
    (mul_le_mul_of_nonneg_right (show 2*(1-s) ≤ 2 by linarith only [h.time.1])
      (show 0 ≤ 3/(n:ℝ) by positivity))
  have ht := (mul_le_mul_of_nonneg_left (cost_loss q hp hi) h.time.1).trans
    (mul_le_of_le_one_left (by positivity) h.time.2.le)
  rw [excess_eq q hp,level,sub_add_cancel,ActionRate.onsite,diagonalConstant,add_div]
  constructor
  · rw [show 2*(3/(n:ℝ)) = 6/n by ring] at he
    linarith only [he,ht]
  exact add_le_add (mul_le_of_le_one_right (by linarith only [h.time.2]) hf.2)
    (mul_le_mul_of_nonneg_left hc h.time.1)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
