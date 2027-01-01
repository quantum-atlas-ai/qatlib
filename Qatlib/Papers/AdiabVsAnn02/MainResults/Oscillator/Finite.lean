/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Covers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit compact test functions for both variational levels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}

private def left (i : ℕ) : ℝ := if 1 ≤ i ∧ i ≤ 3 then 1 else 0
private def right (i : ℕ) : ℝ := if 5 ≤ i ∧ i ≤ 7 then 1 else 0

private theorem rectangles (a b : ℝ) (c : ℕ → ℝ) :
    let f := a • left+b • right
    capacity 8 f = a^2+b^2 ∧
    (Grid.mk 8 0 1 zero_lt_one).cost c f =
      a^2*(c 1+c 2+c 3+2*kineticRate)+b^2*(c 5+c 6+c 7+2*kineticRate) := by
  norm_num [capacity,mass₁,jumps,Grid.cost,weighted,Finset.sum_range_succ,left,right]
  constructor <;> ring

/-- Two short disjoint test profiles give finite upper estimates for both levels. -/
theorem feasible (hβ : High α β) (q : Bool) : (candidates q α β).Nonempty := by
  let D : Grid := ⟨8,0,1,zero_lt_one⟩
  obtain ⟨c,hc,_⟩ := D.maximal hβ
  let A := c 1+c 2+c 3+2*kineticRate
  let B := c 5+c 6+c 7+2*kineticRate
  refine ⟨max A B,D,c,left,right,1,hc,?_,?_,zero_lt_one,?_⟩
  · norm_num [D,Dirichlet,left]
  · norm_num [D,Dirichlet,right]
  intro a b hm
  obtain ⟨h₁,h₂⟩ := rectangles a b c
  refine ⟨(h₁.trans hm.1).ge,?_⟩
  have he : a^2*A+b^2*B ≤ a^2*max A B+b^2*max A B :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  rw [← add_mul,hm.1,one_mul] at he
  rw [mul_one]
  exact h₂.trans_le he

/-- Positivity of the two finite scalar levels. -/
theorem scalar_ge (hβ : High α β) (q : Bool) : 1 ≤ scalar q α β :=
  le_csInf (feasible hβ q) fun _ h => candidate_ge h

/-- A test value can be found below any number strictly above the variational level. -/
theorem test_below (hβ : High α β) (h : scalar q α β < L) :
    ∃ y ∈ candidates q α β, y < L := by
  by_contra! hn
  exact (not_le.mpr h) (le_csInf (feasible hβ q) hn)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
