/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.GraphSearch.DistanceShells
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact tetrahedral counts in the native coordinates

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
variable {n k d : ℕ} {u v w : JohnsonVertex n k}

/-- Clearing the denominator in the second binomial coefficient. -/
theorem two_count (hn : 1 ≤ n) : (n.choose 2 : ℝ) * 2 = n*((n:ℝ)-1) := by
  have h : (n.choose 2 : ℝ)*2 = (n.choose 1:ℝ)*((n-1:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right,Nat.cast_sub hn,Nat.cast_one] at h
  exact h

/-- Equation (2) for three-exchange graphs, with no asymptotic replacement. -/
theorem three_count (hn : 2 ≤ n) :
    (n.choose 3 : ℝ)*6 = n*((n:ℝ)-1)*(n-2) := by
  have h : (n.choose 3 : ℝ)*3 = (n.choose 2:ℝ)*((n-2:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [Nat.cast_sub hn,Nat.cast_ofNat] at h
  linear_combination 2*h + ((n:ℝ)-2) * two_count (n := n) (by omega)

/-- With a marked triple there are positive numbers of vertices. -/
theorem count_pos (hn : 3 ≤ n) : (0:ℝ) < (n.choose 3 : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos hn)

/-- The vertex count lies between constant multiples of the cube. -/
theorem volume (hn : 6 ≤ n) :
    (n:ℝ)^3 ≤ 12*(n.choose 3 : ℝ) ∧ (n.choose 3 : ℝ) ≤ (n:ℝ)^3 := by
  have h := three_count (n := n) (by omega)
  have h₆ : (6:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · nlinarith only [h, mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr h₆),
      Nat.cast_nonneg (α := ℝ) n]
  · nlinarith only [h,sq_nonneg ((n:ℝ)-1), pow_nonneg (show (0:ℝ) ≤ n by positivity) 3,h₆]

/-- The number of subsets in each of the four shells around any triple. -/
theorem counts (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    shellCount w 0 = 1 ∧
    (shellCount w 1:ℝ) = 3*((n:ℝ)-3) ∧
    (shellCount w 2:ℝ)*2 = 3*((n:ℝ)-3)*(n-4) ∧
    (shellCount w 3:ℝ)*6 = ((n:ℝ)-3)*(n-4)*(n-5) := by
  have h₂ := two_count (n := n-3) (by omega)
  have h₃ := three_count (n := n-3) (by omega)
  rw [Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat] at h₂ h₃
  refine ⟨by rw [shellCount_eq_choose w 0 (by decide)]; simp,?_,?_,?_⟩
  · rw [shellCount_eq_choose w 1 (by decide),Nat.choose_one_right,Nat.choose_one_right,
      Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ n)]
    norm_num
  · rw [shellCount_eq_choose w 2 (by decide),show Nat.choose 3 2 = 3 by decide,Nat.cast_mul]
    norm_num
    linear_combination 3*h₂
  · rw [shellCount_eq_choose w 3 (by decide),Nat.choose_self,one_mul]
    linear_combination h₃

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
