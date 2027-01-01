/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Clauses
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform averages over a computational register

Pair configurations differing in one spectator bit before summing
over a neighborhood. This gives exact formulas even when its two
endpoint neighborhoods overlap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep

/-- Uniform product expectation on Boolean strings. -/
def avg (f : (V → Bool) → ℂ) : ℂ :=
  ∑ x, star (plus V x) * plus V x * f x

/-- The average of a constant is the constant, also on the empty register. -/
theorem avg_const (z : ℂ) : avg (V := V) (fun _ => z) = z := by
  rw [avg,← Finset.sum_mul]
  have h : ∑ x, star (plus V x) * plus V x = 1 := plus_unit
  rw [h,one_mul]

/-- Constants factor out of the uniform expectation. -/
theorem avg_mul (z : ℂ) (f : (V → Bool) → ℂ) :
    avg (fun x => z * f x) = z * avg f := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Linearity for the two parts of the mixer readout. -/
theorem avg_add (f g : (V → Bool) → ℂ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

/-- A one-bit flip permutes the uniform register. -/
theorem avg_toggle (u : V) (f : (V → Bool) → ℂ) :
    avg (fun x => f (toggle u x)) = avg f := by
  unfold avg
  let e : (V → Bool) ≃ (V → Bool) := ⟨toggle u,toggle u,toggle_twice u,toggle_twice u⟩
  exact e.sum_comp
    (fun x => star (plus V x) * plus V x * f x)

/-- Eliminate one bit using its exact conditional average. -/
theorem by_toggle (u : V) (f g : (V → Bool) → ℂ)
    (h : ∀ x, f x + f (toggle u x) = 2 * g x) : avg f = avg g := by
  have he : (fun x => f x + f (toggle u x)) = fun x => 2 * g x := funext h
  have hm := congrArg avg he
  rw [avg_add,avg_toggle,avg_mul,← two_mul] at hm
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hm

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
