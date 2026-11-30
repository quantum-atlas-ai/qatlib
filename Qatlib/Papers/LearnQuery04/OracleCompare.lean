/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Comparing membership queries and PAC examples

We formalize the finite version-space argument of [ServedioGortler2004],
Lemma 3.8, and the numerical comparisons in Theorems 1.1 and 1.2
([DOI](https://doi.org/10.1137/S0097539704412910)).
The quantum membership and coherent example interfaces have separate responses.
The quantum lower bounds and the classical VC generalization theorem enter the
comparisons explicitly. Selecting a balanced membership query may be expensive.
The arguments count calls to the relevant oracle and leave the computational
separations of Sections 5–8 outside their scope.
-/

namespace Qatlib.Papers.LearnQuery04

/-- The quantum membership response toggles the label bit at a given input. -/
def membershipQuery {X : Type*} (f : X → Bool) (state : X × Bool) : X × Bool :=
  (state.1, (state.2 ^^ f state.1))

/-- A membership query with a blank response register gives the classical label. -/
theorem membership_query_blank {X : Type*} (f : X → Bool) (x : X) :
    membershipQuery f (x, false) = (x, f x) := by
  cases h : f x <;> simp [membershipQuery, h]

/-- A coherent PAC example carries amplitude equal to the square root of the input mass on
the labelled examples. The distribution and its square-root preparation are source inputs. -/
def exampleAmplitude {X : Type*} (mass : X → ℝ) (f : X → Bool) (x : X) (b : Bool) : ℝ :=
  if f x = b then Real.sqrt (mass x) else 0

/-- Measuring a coherent example gives the classical labelled sample law. -/
theorem example_born_eq {X : Type*} (mass : X → ℝ) (f : X → Bool) (x : X) (b : Bool)
    (hmass : 0 ≤ mass x) :
    exampleAmplitude mass f x b ^ 2 = if f x = b then mass x else 0 := by
  by_cases h : f x = b <;> simp [exampleAmplitude, h, Real.sq_sqrt hmass]

/-- Concepts consistent with the answer at the queried point. -/
def survivors {C X : Type*} (label : C → X → Bool) (S : Finset C) (x : X) (answer : Bool) :
    Finset C :=
  S.filter fun c => label c x = answer

/-- The worst-case fraction eliminated by the membership query at this point. -/
def splitFraction {C X : Type*} (label : C → X → Bool) (S : Finset C) (x : X) : ℝ :=
  min ((survivors label S x false).card : ℝ) (survivors label S x true).card / S.card

/-- Either answer to a split of fraction at least `γ` leaves at most the prescribed
fraction of the original version space. -/
theorem survivors_card_le {C X : Type*} [DecidableEq C] (label : C → X → Bool)
    (S : Finset C) (x : X) (answer : Bool) (γ : ℝ) (hne : S.Nonempty)
    (hγ : γ ≤ splitFraction label S x) :
    ((survivors label S x answer).card : ℝ) ≤ (S.card : ℝ) * (1 - γ) := by
  have hdis : Disjoint (survivors label S x false) (survivors label S x true) := by
    apply Finset.disjoint_left.mpr
    intro c hf ht
    have hfalse := (Finset.mem_filter.mp hf).2
    simp [survivors, hfalse] at ht
  have hpartition : survivors label S x false ∪ survivors label S x true = S := by
    ext c
    cases h : label c x <;> simp [survivors, h]
  have hcard : ((survivors label S x false).card : ℝ) + (survivors label S x true).card =
      S.card := by
    exact_mod_cast (Finset.card_union_of_disjoint hdis).symm.trans (congrArg Finset.card hpartition)
  have hsize : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hsmall := (le_div_iff₀ hsize).mp hγ
  have hf := hsmall.trans (min_le_left _ _)
  have ht := hsmall.trans (min_le_right _ _)
  rw [mul_sub, mul_one, mul_comm (S.card : ℝ) γ]
  cases answer <;> linarith

/-- Follow a version-space query strategy for at most the specified number of calls.
A singleton version space is already sufficient to identify the target. -/
def candidatesAfter {C X : Type*} (label : C → X → Bool) (pick : Finset C → X)
    (target : C) (initial : Finset C) : ℕ → Finset C
  | 0 => initial
  | t + 1 =>
    let current := candidatesAfter label pick target initial t
    if current.card ≤ 1 then current
    else survivors label current (pick current) (label target (pick current))

/-- Version-space updates retain the target and stay within the original class. -/
theorem candidates_after_invariants {C X : Type*} (label : C → X → Bool)
    (pick : Finset C → X) (target : C) (initial : Finset C) (hmem : target ∈ initial)
    (t : ℕ) :
    target ∈ candidatesAfter label pick target initial t ∧
      candidatesAfter label pick target initial t ⊆ initial := by
  induction t with
  | zero => exact ⟨hmem, Finset.Subset.rfl⟩
  | succ t ih =>
    simp only [candidatesAfter]
    split
    · exact ih
    · exact ⟨Finset.mem_filter.mpr ⟨ih.1, rfl⟩, (Finset.filter_subset _ _).trans ih.2⟩

/-- A strategy with a uniform split guarantee identifies the target as soon as the
geometric upper bound on the remaining number of candidates is strictly below two. -/
theorem identify_of_balanced_queries {C X : Type*} [DecidableEq C] (label : C → X → Bool)
    (pick : Finset C → X) (initial : Finset C) (target : C) (hmem : target ∈ initial)
    (γ : ℝ) (hγ : γ ≤ 1)
    (hsplit : ∀ S ⊆ initial, 2 ≤ S.card → γ ≤ splitFraction label S (pick S))
    (t : ℕ) (hbudget : (1 - γ) ^ t * (initial.card : ℝ) < 2) :
    candidatesAfter label pick target initial t = {target} := by
  have hinv := candidates_after_invariants label pick target initial hmem
  have hdecay (r : ℕ) :
      (candidatesAfter label pick target initial r).card ≤ 1 ∨
        ((candidatesAfter label pick target initial r).card : ℝ) ≤
          (1 - γ) ^ r * initial.card := by
    induction r with
    | zero => right; simp [candidatesAfter]
    | succ r ih =>
      let S := candidatesAfter label pick target initial r
      by_cases hone : S.card ≤ 1
      · left
        change (if S.card ≤ 1 then S else
          survivors label S (pick S) (label target (pick S))).card ≤ 1
        rw [ite_eq_left hone]
        exact hone
      · right
        have hs := (hinv r).2
        have hS : S.Nonempty := ⟨target, (hinv r).1⟩
        have hsplit' := hsplit S hs (by omega : 2 ≤ S.card)
        change ((if S.card ≤ 1 then S else
          survivors label S (pick S) (label target (pick S))).card : ℝ) ≤
          (1 - γ) ^ (r + 1) * initial.card
        rw [ite_eq_right hone, pow_succ]
        calc
          _ ≤ (S.card : ℝ) * (1 - γ) := survivors_card_le label S _ _ γ hS hsplit'
          _ ≤ ((1 - γ) ^ r * initial.card) * (1 - γ) :=
            mul_le_mul_of_nonneg_right (ih.resolve_left hone) (sub_nonneg.mpr hγ)
          _ = _ := by ring
  have hcard : (candidatesAfter label pick target initial t).card ≤ 1 := by
    rcases hdecay t with h | h
    · exact h
    · have hlt : (candidatesAfter label pick target initial t).card < 2 := by
        exact_mod_cast h.trans_lt hbudget
      omega
  apply Finset.Subset.antisymm
  · intro c hc
    exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard c hc target (hinv t).1)
  · exact Finset.singleton_subset_iff.mpr (hinv t).1

/-- Lemma 3.8's logarithmic query schedule suffices to reduce the version space to the
target. The split condition is required for every remaining nonsingleton subset. -/
theorem identify_of_log_query_budget {C X : Type*} [DecidableEq C] (label : C → X → Bool)
    (pick : Finset C → X) (initial : Finset C) (target : C) (hmem : target ∈ initial)
    (γ : ℝ) (hγ : γ ≤ 1)
    (hsplit : ∀ S ⊆ initial, 2 ≤ S.card → γ ≤ splitFraction label S (pick S))
    (t : ℕ) (hbudget : Real.log (initial.card : ℝ) ≤ (t : ℝ) * γ) :
    candidatesAfter label pick target initial t = {target} := by
  have hcard : (0 : ℝ) < initial.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨target, hmem⟩
  have hsize := (Real.log_le_iff_le_exp hcard).mp hbudget
  have hstep : 1 - γ ≤ Real.exp (-γ) := by
    simpa [sub_eq_add_neg, add_comm] using (Real.add_one_le_exp (-γ))
  have hdecay : (1 - γ) ^ t ≤ Real.exp (-(t : ℝ) * γ) := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hγ) hstep _
  apply identify_of_balanced_queries label pick initial target hmem γ hγ hsplit t
  calc
    _ ≤ Real.exp (-(t : ℝ) * γ) * Real.exp ((t : ℝ) * γ) :=
      mul_le_mul hdecay hsize hcard.le (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    _ < 2 := by norm_num

/-- The exact membership-query comparison combines the two quantum lower bounds with
the logarithmic classical search budget, keeping their constants explicit. -/
theorem exact_query_budget_le (dimension quantum logCard invSplit sizeFactor splitFactor : ℝ)
    (hlog : 0 ≤ logCard) (hsplit : invSplit ≤ splitFactor * quantum ^ 2)
    (hsize : logCard ≤ sizeFactor * dimension * quantum)
    (hfactor : 0 ≤ splitFactor) :
    logCard * invSplit ≤ sizeFactor * splitFactor * dimension * quantum ^ 3 := by
  calc
    _ ≤ logCard * (splitFactor * quantum ^ 2) := mul_le_mul_of_nonneg_left hsplit hlog
    _ ≤ (sizeFactor * dimension * quantum) * (splitFactor * quantum ^ 2) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by ring

/-- The PAC sample comparison retains the accuracy and confidence terms from the
classical VC theorem. The quantum VC lower bound and the classical upper bound are premises. -/
theorem pac_sample_budget_le (n quantum classicalSamples vc ε δ upper lower : ℝ)
    (hε : 0 < ε) (hεone : ε ≤ 1) (hupper : 0 ≤ upper)
    (hclassical : classicalSamples ≤ upper * (Real.log (1 / δ) / ε + vc * (Real.log (1 / ε) / ε)))
    (hquantum : vc ≤ lower * n * quantum) :
    classicalSamples ≤ upper *
      (Real.log (1 / δ) / ε + (lower * n * quantum) * (Real.log (1 / ε) / ε)) := by
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa using hεone))
  exact hclassical.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hquantum (div_nonneg hlog hε.le))) hupper)

end Qatlib.Papers.LearnQuery04
