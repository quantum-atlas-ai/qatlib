/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.CenteredScore
public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Examples
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A full-scope family with unary and binary signed constraints

The D binary labels form a star and every other label is a new unary
literal. The scopes are distinct. All predicates are nonconstant and
have a nonzero full-scope coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Unary

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport

/-- One private site per label and a shared center. -/
abbrev Site (m : ℕ) := Option (Fin m)

variable {m D : ℕ}

/-- Unary and binary scopes of one star. -/
def scope (D : ℕ) (i : Fin m) : Finset (Site m) :=
  if i.val < D then {some i,none} else {some i}

/-- Independent signed parity tests. -/
def family (D : ℕ) (hm : 0 < m) : CSPFamily (Site m) Bool where
  m := m
  hm := hm
  scope := scope D
  pred i p := xorPredicate (scope D i) (sgn p)
  pred_scope _ _ := rfl
  law := uniformBool

/-- Each site other than the center identifies its unique label. -/
theorem leaf (D : ℕ) (i j : Fin m) : some i ∈ scope D j ↔ i = j := by
  unfold scope
  split <;> simp

/-- Distinctness holds as sets, including between unary and binary labels. -/
theorem distinct (D m : ℕ) : Function.Injective (scope (m := m) D) := by
  intro i j h
  apply (leaf D i j).mp
  rw [← h,leaf]

/-- Every label has a nonempty scope. -/
theorem nonempty (D : ℕ) (i : Fin m) : (scope D i).Nonempty :=
  ⟨_,(leaf D i i).mpr rfl⟩

/-- Any common site of two distinct scopes must be the center. -/
theorem overlap (D : ℕ) (i j : Fin m) (h : i ≠ j) :
    scope D i ∩ scope D j ⊆ {none} := by
  rintro (_|a) ha
  · simp
  · simp only [Finset.mem_inter,leaf] at ha
    exact (h (ha.1.symm.trans ha.2)).elim

variable (hm : 0 < m)

/-- The center has exactly D active incidences in the hypergraph. -/
theorem center (hd : D ≤ m) :
    (Dependence.atVertex (family D hm).scope none).card = D := by
  have he (i : Fin m) : none ∈ scope D i ↔ i.val < D := by
    unfold scope
    split <;> simp_all
  change (Finset.univ.filter fun i : Fin m => none ∈ scope D i).card = D
  simp only [he,Fin.card_filter_val_lt,min_eq_right hd]

/-- Every other site has degree one. -/
theorem degree (hD : 0 < D) (hd : D ≤ m) : (family D hm).BoundedDegree D := by
  rintro (_|i)
  · exact (center hm hd).le
  · change (Finset.univ.filter fun j : Fin m => some i ∈ scope D j).card ≤ D
    refine le_trans (b := 1) (Finset.card_le_one.mpr ?_) hD
    intro a ha b hb
    simp only [Finset.mem_filter,leaf] at ha hb
    exact ha.2.symm.trans hb.2

/-- Uniform upper bound two on the arities. -/
theorem arity (D : ℕ) : (family D hm).BoundedArity 2 := by
  intro i
  change (scope D i).card ≤ 2
  unfold scope
  split <;> simp

/-- Typicality of each signed table law. -/
theorem typical (D : ℕ) : (family D hm).Typical :=
  fun i => typical_xor (nonempty D i)

/-- Full Boolean range, with no constant predicates. -/
theorem boolean (D : ℕ) (i : Fin m) (p : Bool) (x : Site m → Bool) :
    ((family D hm).pred i p).val x = 0 ∨ ((family D hm).pred i p).val x = 1 := by
  change (xorPredicate (scope D i) (sgn p)).val x = 0 ∨
    (xorPredicate (scope D i) (sgn p)).val x = 1
  rcases charFun_eq_one_or_neg_one (scope D i) x with h|h <;>
    cases p <;> norm_num [xorPredicate,h]

/-- Every table has a full-scope coefficient of magnitude one half. -/
theorem top (D : ℕ) (i : Fin m) (p : Bool) :
    Walsh.coeff ((family D hm).pred i p).val ((family D hm).scope i) ≠ 0 := by
  change Walsh.coeff (xorPredicate (scope D i) (sgn p)).val (scope D i) ≠ 0
  rw [Walsh.xor_top (nonempty D i)]
  cases p <;> norm_num

end Qatlib.Papers.QAOACSP16.MainResults.Unary
