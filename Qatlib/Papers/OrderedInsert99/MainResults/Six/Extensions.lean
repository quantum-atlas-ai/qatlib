/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Cycle
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiPolynomialHelpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The periodic and antiperiodic extensions of six coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}


open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-- Equations for the autocorrelations of the intermediate vector. -/
def Valid (v : Vec) : Prop := ∀ k, pair v v k = (target k:ℝ)/6

def front (i : Fin 6) : Z := ⟨i.val, by omega⟩

def fold (i : Z) : Fin 6 := ⟨i.val%6, by omega⟩

/-- Periodic extension of the real coefficients. -/
def plus (v : Vec) (i : Z) := v (fold i)

/-- Antiperiodic extension, with the sign convention of the oracle. -/
def minus (v : Vec) (i : Z) := if i.val < 6 then v (fold i) else -v (fold i)

theorem plus_half (v : Vec) (i : Z) : plus v (i+6) = plus v i := by
  have h : ∀ p : Z, fold (p+6) = fold p := by decide +kernel
  rw [plus, plus, h]

theorem minus_half (v : Vec) (i : Z) : minus v (i+6) = -minus v i := by
  have h : ∀ p : Z, fold (p+6) = fold p ∧ ((p+6).val < 6 ↔ ¬p.val < 6) := by
    decide +kernel
  simp only [minus, (h i).1, (h i).2]
  split <;> simp_all

theorem half_corr (f : Column) (s : ℝ) (h : ∀ i, f (i+6) = s * f i) (hs : s^2 = 1)
    (t : Z) : corr f f t = 2 * ∑ i, f (front i) * f (front i+t) := by
  have he (i : Fin 6) : (⟨6+i.val, by omega⟩ : Z) = front i + 6 := by
    ext
    rw [Fin.val_add]
    simp [front, Nat.mod_eq_of_lt (show i.val + 6 < 12 by omega), add_comm]
  have hstep (i : Fin 6) :
      f (front i+6) * f (front i+6+t) = f (front i) * f (front i+t) := by
    rw [show front i+6+t = front i+t+6 by abel, h, h]
    calc
      _ = s^2 * (f (front i) * f (front i+t)) := by ring
      _ = _ := by rw [hs, one_mul]
  rw [two_mul, corr, ti_sum_halves 6]
  simp only [he, hstep]
  rfl

theorem offset_half (f g : Column) (s : ℝ) (h : ∀ i, g (i+6) = s*g i) (t : Z) :
    corr f g (t+6) = s * corr f g t := by
  rw [corr, corr, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← add_assoc, h]
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Six
