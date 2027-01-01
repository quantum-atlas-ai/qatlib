/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Angles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The independent cosine parameters at three queries
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



/-- Complementary frequencies j and n-j use the same coordinate. -/
def slot (i : Fin n) (hi : i.val ≠ 0) : Fin (n/2) :=
  ⟨min i.val (n-i.val) - 1, by omega⟩

/-- A cosine coefficient contributes half its value to each Laurent term. -/
def vector (a : Fin (n/2) → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val = 0 then 1 else a (slot i hi) / 2

theorem vector_zero [NeZero n] (a : Fin (n/2) → ℝ) : vector (n := n) a 0 = 1 := by
  simp [vector]

theorem vector_symm (a : Fin (n/2) → ℝ) : Symmetric (vector (n := n) a) := by
  intro i
  by_cases hi : i.val = 0
  · simp [mirrorIndex, hi]
  have hm := mirror_val i hi
  have hn : (mirrorIndex i).val ≠ 0 := by omega
  have he : slot i hi = slot (mirrorIndex i) hn := by
    ext
    simp only [slot]
    omega
  simp only [vector, dite_eq_right hi, dite_eq_right hn, he]

/-- A canonical representative for each frequency pair. -/
def representative (n : ℕ) (j : Fin (n/2)) : Fin n := ⟨j.val+1, by omega⟩

theorem coordinate (a : Fin (n/2) → ℝ) (j : Fin (n/2)) :
    2 * vector a (representative n j) = a j := by
  have hp : (representative n j).val ≠ 0 := by simp [representative]
  have he : slot _ hp = j := by
    ext
    simp only [slot, representative]
    omega
  rw [vector, dite_eq_right hp, he]
  ring

theorem vector_injective (n : ℕ) : Function.Injective (vector (n := n)) := by
  intro a b h
  ext j
  rw [← coordinate a j, h, coordinate]

theorem all_vectors [NeZero n] (v : Fin n → ℝ) (h₀ : v 0 = 1) (h : Symmetric v) :
    ∃ a : Fin (n/2) → ℝ, v = vector a := by
  refine ⟨fun j => 2*v (representative n j), ?_⟩
  ext i
  by_cases hi : i.val = 0
  · rw [show i = 0 from Fin.ext hi, h₀, vector_zero]
  rw [vector, dite_eq_right hi]
  have hm := mirror_val i hi
  have he : representative n (slot i hi) = i ∨
      representative n (slot i hi) = mirrorIndex i := by
    simp only [Fin.ext_iff, representative, slot]
    omega
  rcases he with he|he
  · rw [he]
    ring
  · rw [he, h i]
    ring

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
