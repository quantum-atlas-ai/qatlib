/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Thom
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# A finite answer alphabet for exact optimization

An endpoint symbol or a derivative word specifies the absolute angle.
One more bit selects its orientation. The cost comparison quantifies
over all admissible cosines, so ties are accepted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Set
open Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

/-- None names the endpoint. A nonempty word names an algebraic root. -/
abbrev Name (d : ℕ) := Option (Fin (d+1) → Ordering)

/-- The orientation bit selects the negative branch when true. -/
abbrev Code (d : ℕ) := Name d × Bool

variable {d : ℕ}

/-- A name is interpreted with the common lower endpoint and the
specialized critical polynomial. -/
def names (c : ℝ) (p : ℝ[X]) (z : Name d) (x : ℝ) : Prop :=
  match z with
  | none => x = c
  | some a => p.eval x = 0 ∧ thom d p x = a

/-- The root word identifies at most one real value, even if several
different names are valid optimizers. -/
theorem unique_name {c x y : ℝ} {p : ℝ[X]} {z : Name d}
    (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (hx : names c p z x) (hy : names c p z y) : x = y := by
  cases z with
  | none => exact Eq.trans hx (Eq.symm hy)
  | some a => exact thom_unique hd hp hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- The chosen sign makes the value at ± arccos x nonnegative. -/
def oriented (b : Bool) (a : ℝ) : Prop := if b then a ≤ 0 else 0 ≤ a

/-- A correct output code. The comparison uses a polynomial equal to
the squared physical score up to a fixed positive factor. -/
def accepts (c : ℝ) (p w s : ℝ[X]) (z : Code d) : Prop :=
  ∃ x ∈ Icc (0 : ℝ) 1, c ≤ x ∧ names c p z.1 x ∧ oriented z.2 (w.eval x) ∧
    ∀ y ∈ Icc (0 : ℝ) 1, c ≤ y → s.eval y ≤ s.eval x

variable {R : Type} [CommRing R]

private theorem orient_decision (w : R) (b : Bool) :
    Decided (fun u : R →+* ℝ => oriented b (u w)) := by
  cases b
  · exact (Decided.le 0 w).congr fun _ => by simp [oriented]
  exact (Decided.le w 0).congr fun _ => by simp [oriented]

private def root_test (c : R) (p : R[X]) (z : Name d) (u : R[X] →+* ℝ) : Prop :=
  match z with
  | none => u X = u (C c)
  | some a => u p = 0 ∧ ∀ j : Fin (d+1), direction (u ((derivative (R := R))^[j.val] p)) = a j

private theorem root_decision (c : R) (p : R[X]) (z : Name d) :
    Decided (root_test c p z) := by
  cases z with
  | none => exact Decided.equal X (C c)
  | some a =>
    have h : Decided (fun u : R[X] →+* ℝ => u p = 0) :=
      (Decided.equal p 0).congr fun _ => by simp
    exact h.and (Decided.all fun j : Fin (d+1) =>
      Decided.sign ((derivative (R := R))^[j.val] p) (a j))

private theorem root_iff (c : R) (p : R[X]) (z : Name d) (u : R →+* ℝ) (x : ℝ) :
    root_test c p z (eval₂RingHom u x) ↔ names (u c) (p.map u) z x := by
  cases z with
  | none => simp [root_test,names]
  | some a =>
    simp only [root_test,names,coe_eval₂RingHom,eval₂_eq_eval_map,thom,funext_iff,
      iterate_derivative_map]

private theorem compare_decision (c : R) (s : R[X]) :
    Decided (fun u : R[X] →+* ℝ => ∀ y ∈ Icc (0 : ℝ) 1,
      u (C c) ≤ y → (s.map C).eval₂ u y ≤ u s) := by
  have h := (Decided.le (C (C c)) X).implies (Decided.le (s.map C) (C s))
  exact h.forall_unit.congr fun _ => by simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]

/-- Two applications of sign projection eliminate the maximizing point
and its arbitrary competitor. -/
theorem decision (c : R) (p w s : R[X]) (z : Code d) :
    Decided fun u => accepts (u c) (p.map u) (w.map u) (s.map u) z := by
  have h := (Decided.le (C c) X).and ((root_decision c p z.1).and
    ((orient_decision w z.2).and (compare_decision c s)))
  refine h.exists_unit.congr fun u => ?_
  simp only [accepts, root_iff, coe_eval₂RingHom, eval₂_eq_eval_map, map_map,
    eval₂RingHom_comp_C, Polynomial.map_C, Polynomial.map_X, eval_C, eval_X]

/-- The output alphabet and every test are fixed before specialization. -/
theorem code_table (d : ℕ) (c : R) (p w s : R[X]) :
    ∃ (t : Finset R) (read : (↥t → Ordering) → Code d), ∀ u : R →+* ℝ,
      (∃ z : Code d, accepts (u c) (p.map u) (w.map u) (s.map u) z) →
        accepts (u c) (p.map u) (w.map u) (s.map u) (read (observations t u)) :=
  lookup (A := fun z u => accepts (u c) (p.map u) (w.map u) (s.map u) z)
    (decision c p w s)

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
