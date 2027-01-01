/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Window
public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Linear
import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Local evaluation for the one-angle optimization on page 4
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

/-- The set of input bits needed for the marked triple. -/
def bits (A : E3Instance n) (p : Triple n) := footprint (presentTriples A) p

/-- One independent row of the local truth table. -/
abbrev Row (A : E3Instance n) (p : Triple n) := ↥(bits A p) → Bool

/-- Zero extension of a local bit pattern to the full input register. -/
def extend (x : Row A p) : Basis n := fun i =>
  if h : i ∈ bits A p then x ⟨i,h⟩ else false

/-- At most 2^(6D+3) rows are needed for each of the m marked terms. -/
theorem row_count (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D) :
    Fintype.card (Row A p) ≤ 2^(6*D+3) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (footprint_card ((bounded_iff A D).mpr hb) hp)

/-- Agreement on the local bits fixes each signed term in its window. -/
theorem term_local {x y : Basis n} (h : ∀ i ∈ bits A p, x i = y i)
    {q : Triple n} (hq : q ∈ group (presentTriples A) p) :
    term A q x = term A q y := by
  simp only [term,spin_product]
  exact congrArg ((A.d q : ℝ) * ·) (Moments.chi_agree q.sites fun i hi => h i (in_footprint hq hi))

/-- Both the signed readout and its integer frequency can be evaluated
locally. No optimization cost is hidden in a full 2^n average. -/
theorem restrict (hp : p ∈ presentTriples A) (f : ℝ → ℝ → ℝ) :
    (𝔼 x : Basis n, f (term A p x) (changeAt A p x)) =
      𝔼 x : Row A p, f (term A p (extend x)) (changeAt A p (extend x)) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ bits A p) (fun _ => Bool)
  let g (x : Row A p) := f (term A p (extend x)) (changeAt A p (extend x))
  refine Eq.trans (Fintype.expect_equiv e _ (fun y => g y.1) ?_) ?_
  · intro x
    have h (i) (hi : i ∈ bits A p) : x i = extend (e x).1 i := by
      simp [e,extend,Equiv.piEquivPiSubtypeProd,hi]
    have hz : changeAt A p x = changeAt A p (extend (e x).1) := by
      rw [change_eq hp,change_eq hp]
      exact Finset.sum_congr rfl fun _ hq => term_local h hq
    dsimp only [g]
    rw [hz,term_local h (show p ∈ group (presentTriples A) p from Finset.mem_insert_self _ _)]
  · rw [Cube.product]
    simp only [Fintype.expect_const,g]

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
