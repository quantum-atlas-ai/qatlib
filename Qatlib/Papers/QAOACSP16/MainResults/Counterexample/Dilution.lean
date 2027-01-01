/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.PredicateFour.FamilySupport
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Dilution of typical binary constraints

The first D scopes form a star with independent signed XOR
predicates. Every further scope is disjoint and is assigned the
constant true predicate. All scopes remain distinct as sets.
The family satisfies Definition 3 while its possible advantage
is at most D/(2m).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dilution

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open PredicateFour.FamilySupport

/-- One private endpoint per clause, a shared center, and a
second private endpoint for each inactive clause. -/
abbrev Site (m : ℕ) := Fin m ⊕ Option (Fin m)

variable {m D : ℕ}

/-- Distinct two-site scopes. -/
def pair (D : ℕ) (i : Fin m) : Finset (Site m) :=
  {Sum.inl i,Sum.inr (if i.val < D then none else some i)}

/-- The private endpoint identifies the clause. -/
theorem distinct (D m : ℕ) : Function.Injective (pair (m := m) D) := by
  intro i j h
  have hi : Sum.inl i ∈ pair D j := by rw [← h];simp [pair]
  simpa [pair] using hi

/-- The inactive Boolean predicate, with its declared support. -/
def certain (S : Finset (Site m)) : Predicate (Site m) where
  scope := S
  val _ := 1
  locality _ _ _ := rfl

/-- The probability space uses independent fair bits at every
clause, including those that ignore their bit. -/
def family (D : ℕ) (hm : 0 < m) : CSPFamily (Site m) Bool where
  m := m
  hm := hm
  scope := pair D
  pred i p := if i.val < D then xorPredicate (pair D i) (sgn p) else certain (pair D i)
  pred_scope i p := by split <;> rfl
  law := uniformBool

variable (hm : 0 < m)

/-- All scopes have arity two. -/
theorem binary (D : ℕ) (i : Fin m) : ((family D hm).scope i).card = 2 := by
  simp [family,pair]

/-- The center actually occurs D times, so increasing the
declared degree is unnecessary. -/
theorem center (hd : D ≤ m) :
    (Finset.univ.filter fun i => Sum.inr none ∈ (family D hm).scope i).card = D := by
  change (Finset.univ.filter fun i : Fin m => Sum.inr none ∈ pair D i).card = D
  have h (i : Fin m) : Sum.inr none ∈ pair D i ↔ i.val < D := by
    by_cases hi : i.val < D <;> simp [pair,hi]
  simp only [h,Fin.card_filter_val_lt,min_eq_right hd]

/-- No other vertex has larger degree. -/
theorem degree (hD : 0 < D) (hd : D ≤ m) : (family D hm).BoundedDegree D := by
  intro v
  change (Finset.univ.filter fun i : Fin m => v ∈ pair D i).card ≤ D
  rcases v with i|(_|i)
  · refine le_trans (b := 1) ?_ hD
    apply Finset.card_le_one.mpr
    intro j hj k hk
    simp [pair] at hj hk
    exact hj.symm.trans hk
  · exact (center hm hd).le
  · refine le_trans (b := 1) ?_ hD
    have h (j : Fin m) (hj : Sum.inr (some i) ∈ pair D j) : i = j := by
      by_cases hh : j.val < D <;> simp [pair,hh] at hj
      exact hj
    exact Finset.card_le_one.mpr fun j hj k hk =>
      (h j (Finset.mem_filter.mp hj).2).symm.trans (h k (Finset.mem_filter.mp hk).2)

/-- The full predicate family takes values in the Boolean range. -/
theorem boolean (D : ℕ) : (family D hm).BooleanValues := by
  intro i p z
  change (if i.val < D then xorPredicate (pair D i) (sgn p) else
    certain (pair D i)).val z ∈ Set.Icc (0:ℝ) 1
  split
  · exact xorPredicate_mem _ _ _
  · exact ⟨zero_le_one,le_rfl⟩

/-- Typicality as stated in Eq. (2.2), separately at every scope. -/
theorem typical (D : ℕ) : (family D hm).Typical := by
  intro i
  change IsTypical (fun p => if i.val < D then xorPredicate (pair D i) (sgn p)
    else certain (pair D i)) uniformBool
  by_cases hi : i.val < D
  · simp only [hi,ite_true]
    exact typical_xor (by simp [pair])
  · intro z
    simp only [hi,ite_false,uniformBool_expect,constraintMean,certain,uniformExpect_const]
    norm_num

/-- The baseline is independent of all outcomes, since an XOR
predicate has uniform mean one half for either sign. -/
theorem mean (hd : D ≤ m) (ω : Fin m → Bool) :
    mu ((family D hm).instance ω) = 1 - (D:ℝ)/(2*m) := by
  have h (i : Fin m) :
      constraintMean ((family D hm).pred i (ω i)) =
        1 - (if i.val < D then (1:ℝ) else 0) / 2 := by
    change constraintMean (if i.val < D then xorPredicate (pair D i) (sgn (ω i))
      else certain (pair D i)) = _
    split
    · rw [constraintMean_xor (by simp [pair])]
      norm_num
    · rw [constraintMean,certain]
      simp [uniformExpect_const]
  change (∑ i : Fin m, constraintMean ((family D hm).pred i (ω i))) / m = _
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Finset.sum_div,Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hd]
  field_simp

end Qatlib.Papers.QAOACSP16.MainResults.Dilution
