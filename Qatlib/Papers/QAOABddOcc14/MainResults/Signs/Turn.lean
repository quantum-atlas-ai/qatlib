/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Signal
public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Degree

@[expose] public section

/-!
# Independent equation signs at a fixed collection of triples
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

/-- Uniform assignment of the right-hand sides preserves exactly the
declared set of equations. -/
theorem present (ε : T → Bool) : presentTriples (ofAssign T ε) = T := by
  ext p
  by_cases hp : p ∈ T
  · cases hh : ε ⟨p,hp⟩ <;> simp [presentTriples,ofAssign,hp,hh]
  · simp [presentTriples,ofAssign,hp]

/-- Changing signs does not change the maximum occurrence condition. -/
theorem bounded_assign (ε : T → Bool) (D : ℕ) :
    (ofAssign T ε).BoundedOccurrence D ↔ bounded T D := by
  rw [← bounded_iff,present]

/-- Negating just the sign of equation q permutes the uniform space. -/
def turn (T : Finset (Triple n)) (q : Triple n) : Equiv.Perm (T → Bool) where
  toFun ε i := if i.val = q then !(ε i) else ε i
  invFun ε i := if i.val = q then !(ε i) else ε i
  left_inv ε := by
    funext i
    by_cases h : i.val = q <;> simp [h]
  right_inv ε := by
    funext i
    by_cases h : i.val = q <;> simp [h]

/-- Signed phase contribution under assignment ε. -/
def entry (ε : T → Bool) (p : Triple n) (x : Basis n) := term (ofAssign T ε) p x

/-- The entries of present triples take just the two sign values. -/
theorem entry_cases (hp : p ∈ T) (ε : T → Bool) (x : Basis n) :
    entry ε p x = 1 ∨ entry ε p x = -1 :=
  term_cases (by rw [present]; exact hp) x

/-- The active coordinate changes its sign. -/
theorem turn_self (q : Triple n) (ε : T → Bool) (x : Basis n) :
    entry (turn T q ε) q x = -entry ε q x := by
  by_cases h : q ∈ T
  · cases e : ε ⟨q,h⟩ <;> simp [entry,term,ofAssign,h,turn,e]
  · simp [entry,term,ofAssign,h]

/-- Every other coordinate keeps its value. -/
theorem turn_other (h : p ≠ q) (ε : T → Bool) (x : Basis n) :
    entry (turn T q ε) p x = entry ε p x := by
  by_cases hp : p ∈ T <;> simp [entry,term,ofAssign,hp,turn,h]

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
