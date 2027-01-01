/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Gibbs
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The low-weight event after an arbitrary sequence of bath proposals

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing
open scoped Classical

/-- A bounded event recording a low fraction at a checkpoint of the
temperature schedule. -/
def lowEvent (z : Bits n) : ℝ :=
  if fraction n (hammingWeight z) ∈ Set.Icc (0.028:ℝ) 1 then 0 else 1

/-- Probability of the low event at a specified terminal checkpoint,
computed by the actual bit kernel with uniform initialization. -/
def observed (n : ℕ) (l : List Bath) :=
  avg (fair n) (l.foldr (uniformStep (cost13 3 n)) lowEvent)

/-- Equilibrium prediction for the same event. -/
def predicted (a : ℝ) (n : ℕ) := ∑ z : Bits n, gibbs a z*lowEvent z

/-- The complement is exactly the layer region bounded in the
low-temperature concentration theorem. -/
theorem prediction_eq (a : ℝ) (n : ℕ) :
    predicted a n = 1-mass a n (Set.Icc 0.028 1) := by
  rw [predicted,← gibbs_event]
  conv_rhs => lhs;rw [← gibbs_total a n]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : fraction n (hammingWeight z) ∈ Set.Icc (0.028:ℝ) 1
  · simp only [lowEvent,ite_eq_left h,mul_zero,mul_one,sub_self]
  simp only [lowEvent,ite_eq_right h,mul_zero,mul_one,sub_zero]

/-- The endpoint continuation remains a probability. -/
theorem endpoint_range (hn : 0 < n) (l : List Bath) (z : Bits n) :
    l.foldr (uniformStep (cost13 3 n)) lowEvent z ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing z with
  | nil =>
    rw [List.foldr_nil,lowEvent]
    split <;> simp
  | cons b l ih =>
    rw [List.foldr_cons]
    exact uniform_bounded hn _ _ _ ih z

/-- A terminal sample in the low event requires a visit to the
low-weight band used in the independent hitting-time estimate. -/
theorem endpoint_hit (hn : 0 < n) (l : List Bath) (z : Bits n) :
    l.foldr (uniformStep (cost13 3 n)) lowEvent z ≤
      hit (uniformStep (cost13 3 n)) Annealing.low l z := by
  induction l generalizing z with
  | nil =>
    rw [List.foldr_nil,lowEvent,hit]
    by_cases h : Annealing.low z
    · rw [ite_eq_left h]
      split <;> simp
    have ht : 3*n < 7*hammingWeight z := lt_of_not_ge h
    have hp : 0.028 ≤ fraction n (hammingWeight z) := by
      have hh : (3:ℝ)*n < 7*hammingWeight z := by exact_mod_cast ht
      rw [fraction,le_div_iff₀ (by positivity)]
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) n]
    have he : fraction n (hammingWeight z) ∈ Set.Icc (0.028:ℝ) 1 :=
      ⟨hp,(fraction_mem hn (Annealing.weight_le z)).2⟩
    rw [ite_eq_left he,ite_eq_right h]
  | cons b l ih =>
    by_cases h : Annealing.low z
    · rw [hit,ite_eq_left h]
      exact (endpoint_range hn _ _).2
    rw [hit,ite_eq_right h,List.foldr_cons]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    have ha := b.bounds (cost13 3 n (hammingWeight (flip i z))-cost13 3 n (hammingWeight z))
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) ha.1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr ha.2))

/-- This bound holds for any predetermined list of baths, with no
intermediate tracking premise. -/
theorem observed_bound (hn : 0 < n) (l : List Bath) :
    observed n l ≤ (255/256:ℝ)^n+l.length*(2*(999/1000:ℝ)^n) :=
  (avg_mono (fair_bounds n) (endpoint_hit hn l)).trans (symmetric_hit hn (by decide : 3 ≤ 3) l)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
