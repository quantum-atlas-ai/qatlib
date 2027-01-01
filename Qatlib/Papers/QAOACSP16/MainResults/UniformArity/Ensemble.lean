/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Degrees
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Intersections

@[expose] public section

/-!
# Independent typical Boolean inputs on the entire grid

Every clause has one center and h auxiliary variables. No column
contains repeated variables within a clause. The first two auxiliary
axes determine the three possible exceptional rows.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.CSPFamily PredicateFour.CSPModel Dependence Holes
variable {h s d m : ℕ} (e : Fin m ≃ Center h s × Fin d)

/-- The two coordinates used for the translated overrides. -/
def first (_hh : 3 ≤ h) : Fin h := ⟨0,by omega⟩

/-- The second coordinate is distinct from the first one. -/
def second (_hh : 3 ≤ h) : Fin h := ⟨1,by omega⟩

/-- Complete random instance, with independent copies of the same sign
and translation law. -/
abbrev family (e : Fin m ≃ Center h s × Fin d) (hm : 0 < m) (hh : 3 ≤ h) :
    CSPFamily (Site h s d) (Bool × (Site h s d → Bool)) where
  m := m
  hm := hm
  scope := scope e
  pred i := clause (root e i) (bag e i) (bit e i (first hh)) (bit e i (second hh))
  pred_scope _ _ := rfl
  law := law _ hh

variable (hm : 0 < m) (hh : 3 ≤ h)

/-- Each table is Boolean valued. -/
theorem boolean (i : Fin m) (p : Bool × (Site h s d → Bool)) (x : Site h s d → Bool) :
    ((family e hm hh).pred i p).val x = 0 ∨ ((family e hm hh).pred i p).val x = 1 :=
  Holes.boolean _ _ _ _ (member e i _) (member e i _)
    (fun he => (show first hh ≠ second hh from fun h' =>
      zero_ne_one (congrArg Fin.val h')) (injective_bit e i he)) p x

/-- Typicality at every selected scope. -/
theorem typical : (family e hm hh).Typical :=
  fun i => Holes.typical _ _ _ _ hh (size e i)

/-- Nonvanishing of the entire-scope coefficient, for all sign and
translation outcomes. -/
theorem top (i : Fin m) (p : Bool × (Site h s d → Bool)) :
    Walsh.coeff ((family e hm hh).pred i p).val (scope e i) ≠ 0 :=
  Holes.top _ _ _ _ (member e i _) (member e i _) (separate e i _) p

/-- Each label incident to c is of the marked form used in the
displacement estimate. -/
theorem marked (c : Center h s) (i : Fin m)
    (hi : i ∈ atVertex (scope e) (Sum.inl c)) :
    Marked h (Sum.inl c) ((family e hm hh).pred i) := by
  simp only [atVertex,Finset.mem_filter] at hi
  have he := (at_center e i c).mp hi.2
  subst c
  refine ⟨bag e i,bit e i (first hh),bit e i (second hh),size e i,separate e i _,
    member e i _,member e i _,?_,rfl⟩
  intro h'
  exact zero_ne_one (congrArg Fin.val (injective_bit e i h'))

/-- The full random partition estimate specializes to every center,
uniformly over all choices of fallback bits. -/
theorem marked_gain (c : Center h s) (b : Site h s d → Bool)
    (hc : 2*(d:ℝ) = Holes.size h * Holes.size h) :
    MeanRule.gain (family e hm hh) (Sum.inl c) b ≤
      d * (2*Real.exp (-Holes.size h/1024)) := by
  have he (i : Fin m) (hi : i ∈ atVertex (scope e) (Sum.inl c)) :
      scope e i = insert (Sum.inl c) (bag e i) := by
    simp only [atVertex,Finset.mem_filter] at hi
    rw [(at_center e i c).mp hi.2]
    rfl
  have h' := Holes.random hh (family e hm hh) (Sum.inl c) (bag e) b (typical e hm hh)
    rfl (marked e hm hh c) he (fun i _ => separate e i c) (fun i _ => size e i)
    (disjoint e c) (by rw [show (family e hm hh).scope = scope e from rfl,
      center_degree e c];exact hc)
  exact h'.trans_eq (by rw [show (family e hm hh).scope = scope e from rfl,center_degree])

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
