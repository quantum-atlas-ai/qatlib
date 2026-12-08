/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ExactSimon97.MainResults.AdaptiveLowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A two-query random-tape machine with reply-dependent addresses -/

set_option autoImplicit false

namespace QatlibTests

open Qatlib.Papers.ExactSimon97.MainResults
open Qatlib.Papers.ExactSimon97.MainResults.Adaptive

private def unitWord (i : Fin 4) : BoolVec 4 := fun j => if j = i then 1 else 0

private def query (coin : Bool) : QueryTree 4 := fun j y =>
  if hj : 0 < j then
    if y ⟨0, hj⟩ 0 = 0 then unitWord 0 else unitWord 1
  else
    if coin then unitWord 2 else unitWord 3

private def machine : Machine Bool 4 2 where
  tree := query
  output c y := c ^^ decide (y 1 0 = 1)

example : addressFromReplies (machine.tree true) (fun _ => 0) (0 : Fin 2) = unitWord 2 := by
  simp [machine, addressFromReplies, query]

example : addressFromReplies (machine.tree false) (fun _ => 0) (0 : Fin 2) = unitWord 3 := by
  simp [machine, addressFromReplies, query]

example : addressFromReplies (machine.tree false) (fun _ => 0) (1 : Fin 2) = unitWord 0 := by
  simp [machine, addressFromReplies, query]

example : addressFromReplies (machine.tree false) (fun _ _ => 1) (1 : Fin 2) = unitWord 1 := by
  simp [machine, addressFromReplies, query]

private theorem first_ne_second (c : Bool) (y : Fin 2 → Answer 4) :
    addressFromReplies (machine.tree c) y 0 ≠ addressFromReplies (machine.tree c) y 1 := by
  intro h
  cases c
  · have he := congrFun h (3 : Fin 4)
    by_cases hy : y 0 0 = 0 <;>
      simp [machine, addressFromReplies, query, unitWord, hy] at he
  · have he := congrFun h (2 : Fin 4)
    by_cases hy : y 0 0 = 0 <;>
      simp [machine, addressFromReplies, query, unitWord, hy] at he

private theorem machine_distinct_queries : machine.DistinctQueries := by
  intro c y i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (first_ne_second c y h).elim
  · exact (first_ne_second c y h.symm).elim
  · rfl

private def target (s : BoolVec 4) : Bool := decide (s 0 = 1)

private theorem target_balanced : Balanced target := by
  intro b
  let e : {s : BoolVec 4 // target s = b} ≃ BoolVec 3 := {
    toFun := fun s => Fin.tail s.val
    invFun := fun u => ⟨Fin.cons (if b then 1 else 0) u, by
      cases b <;> simp [target]⟩
    left_inv := by
      intro s
      apply Subtype.ext
      change Fin.cons (if b then 1 else 0) (Fin.tail s.val) = s.val
      have hs := s.property
      unfold target at hs
      have hh : (if b then 1 else 0 : ZMod 2) = s.val 0 := by
        cases b
        · have hz : s.val 0 ≠ 1 := by simpa using hs
          generalize hv : s.val 0 = v at hz ⊢
          fin_cases v
          · rfl
          · exact (hz rfl).elim
        · have ho : s.val 0 = 1 := by simpa using hs
          simp [ho]
      rw [hh, Fin.cons_self_tail]
    right_inv := by
      intro u
      exact Fin.tail_cons _ _
  }
  rw [Nat.card_congr e, word_card]

example :
    probability (fun o : Experiment Bool 4 => ¬ machine.NoCollision o) <
      ((2 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ ∧
    successGivenNoCollision machine target < 1 / 2 + ((2 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ :=
  adaptive_theorem9 machine machine_distinct_queries target target_balanced (by decide)
    (by decide) (by decide)

example :
    probability (machine.Correct target) < 1 / 2 + 2 * ((2 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ :=
  adaptive_theorem9_total machine machine_distinct_queries target target_balanced (by decide)
    (by decide) (by decide)

end QatlibTests
