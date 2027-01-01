/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Mode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled coefficients of the actual cubic Jacobi matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- Magnitude of the coefficient one site to the right. -/
def nextBond (n i : ℕ) (s : ℝ) := scale n*hopping n i s

/-- Magnitude of the coefficient one site to the left. -/
def prevBond (n i : ℕ) (s : ℝ) := if i = 0 then 0 else nextBond n (i-1) s

/-- Scaled diagonal excess over the mean in the given state. -/
def excess (q n i : ℕ) (s : ℝ) (x : ℕ → ℝ) :=
  scale n*Tunneling.onsite q n i s-E q (clip n x) s

/-- At the terminal layer the next coefficient vanishes identically. -/
theorem next_last (n : ℕ) (s : ℝ) : nextBond n n s = 0 := by
  simp [nextBond,hopping,edge]

/-- Nonnegativity independent of the particular layer. -/
theorem next_nonneg (n i : ℕ) (hs : s ≤ 1) : 0 ≤ nextBond n i s :=
  mul_nonneg (by unfold scale; positivity) (hopping_nonneg n i hs)

/-- The left coefficient is also nonnegative at the first site. -/
theorem prev_nonneg (n i : ℕ) (hs : s ≤ 1) : 0 ≤ prevBond n i s := by
  unfold prevBond
  split
  · exact le_rfl
  exact next_nonneg n _ hs

private theorem normalize (hn : 1 ≤ n) (s : ℝ) :
    scale n*field n s*((n:ℝ)/2) = 2*(1-s)*factor n := by
  unfold scale field factor
  rw [Nat.cast_choose_two ℝ,Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

/-- Exact expression for the finite diagonal in terms of the sampling grid. -/
theorem excess_eq (q : ℕ) (hn : 1 ≤ n) (i : ℕ) (s : ℝ) (x : ℕ → ℝ) :
    excess q n i s x = 2*(1-s)*factor n+s*cost q n i-E q (clip n x) s := by
  rw [excess,← normalize hn]
  unfold Tunneling.onsite field cost
  ring

/-- Single factorization used by both adjacent edges. -/
theorem next_eq (hn : 1 ≤ n) (i : ℕ) (s : ℝ) :
    nextBond n i s = 2*(1-s)*factor n*(edge n i/n) := by
  rw [nextBond,← normalize hn]
  unfold hopping field
  field_simp

/-- Right coefficient in terms of the current position, valid up to the last layer. -/
theorem next_position (hn : 1 ≤ n) (i : ℕ) (s : ℝ) :
    nextBond n i s =
      2*(1-s)*factor n*√((position n i+1/(n:ℝ))*(1-position n i)) := by
  rw [next_eq hn,show (position n i+1/(n:ℝ))*(1-position n i) =
    (((i:ℝ)+1)*(n-i))/(n:ℝ)^2 by unfold position; field_simp,
    sqrt_div' _ (sq_nonneg _),sqrt_sq (Nat.cast_nonneg n)]
  rfl

/-- Left coefficient in terms of the current position, valid at zero as well. -/
theorem prev_position (hn : 1 ≤ n) (i : ℕ) (s : ℝ) :
    prevBond n i s =
      2*(1-s)*factor n*√(position n i*(1-position n i+1/(n:ℝ))) := by
  by_cases hi : i = 0
  · simp [hi,prevBond,position]
  rw [prevBond,ite_eq_right hi,next_eq hn,edge,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,
    show position n i*(1-position n i+1/(n:ℝ)) =
      ((i-1+1)*((n:ℝ)-(i-1)))/(n:ℝ)^2 by unfold position; field_simp; ring,
    sqrt_div' _ (sq_nonneg _),sqrt_sq (Nat.cast_nonneg n)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
