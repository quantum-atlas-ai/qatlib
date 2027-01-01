/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Intercalate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The odd cyclic square with a symmetric choice of representatives

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {i j k : Fin 3}

/-- The direction complementary to the given pair. -/
theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

/-- Odd order for the outer Latin square. -/
abbrev High (t : ℕ) := Fin (2*t+1)

variable {t : ℕ}

/-- Sum of the chosen natural representatives. -/
def total (x : Fin 3 → High t) := (x 0).val + (x 1).val + (x 2).val

/-- Compute the total in any order. -/
theorem reorder (x : Fin 3 → High t) (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    total x = (x i).val + (x j).val + (x k).val := by
  unfold total
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all <;> omega

/-- Two layers of constant sum. -/
def balanced (x : Fin 3 → High t) :=
  total x = 2*t ∨ total x = 4*t+1

/-- Complete two labels with their unique negative sum minus one
modulo the odd order. -/
theorem balance (a b : High t) :
    ∃! c : High t, a.val+b.val+c.val = 2*t ∨ a.val+b.val+c.val = 4*t+1 := by
  by_cases h : a.val + b.val ≤ 2*t
  · refine ⟨⟨2*t-(a.val+b.val),by omega⟩,.inl (by change a.val+b.val+(2*t-(a.val+b.val)) = 2*t; omega),?_⟩
    intro c hc
    apply Fin.ext
    simp
    omega
  · refine ⟨⟨4*t+1-(a.val+b.val),by omega⟩,.inr (by change a.val+b.val+(4*t+1-(a.val+b.val)) = 4*t+1; omega),?_⟩
    intro c hc
    apply Fin.ext
    simp
    omega

/-- The cyclic outer square has three interchangeable directions. -/
def outer (t : ℕ) : Board (High t) where
  valid := balanced
  fill := by
    intro i j hij a b
    obtain ⟨k,hi,hj⟩ := third i j hij
    obtain ⟨c,hc,hu⟩ := balance a b
    let z : Fin 3 → High t := fun l => if l = i then a else if l = j then b else c
    have ha : z i = a := by simp [z]
    have hb : z j = b := by simp [z,hij.symm]
    have hd : z k = c := by simp [z,hi.symm,hj.symm]
    refine ⟨z,⟨?_,ha,hb⟩,?_⟩
    · unfold balanced
      rw [reorder z hij hi hj,ha,hb,hd]
      exact hc
    rintro y ⟨hy,ya,yb⟩
    unfold balanced at hy
    rw [reorder y hij hi hj,ya,yb] at hy
    funext l
    have hl : l = i ∨ l = j ∨ l = k := by omega
    rcases hl with rfl|rfl|rfl
    · exact ya.trans ha.symm
    · exact yb.trans hb.symm
    · exact (hu (y _) hy).trans hd.symm

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
