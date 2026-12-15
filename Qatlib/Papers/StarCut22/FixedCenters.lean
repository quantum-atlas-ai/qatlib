/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.StarQuotient.Contraction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Fixed-center star contraction

We formalize the deterministic cut and vertex-count conclusions of [ApersEtAl22],
Technique 2.1, and the exact product calculation for independent uniform choices in
Section 4.1. The [locked paper](https://arxiv.org/pdf/2201.05674v1) bounds the probability
of choosing good centers and implements the neighborhood and cut queries. Here a
neighborhood implementation supplies its correctness and per-call query cap.
-/

open scoped BigOperators
open Qatlib.Concepts.StarQuotient.Contraction

namespace Qatlib.Papers.StarCut22.FixedCenters

variable {V E : Type*} [Fintype E] {G : SimpleGraph V}

/-- Permitted choices for a fixed vertex, with a single stay-put choice when no contraction
edge is available or the vertex is itself a center. -/
def CenterChoice (G : SimpleGraph V) (R : Finset V) (v u : V) : Prop :=
  (v ∈ R → u = v) ∧
    (v ∉ R → (u ∈ R ∧ G.Adj v u) ∨ (u = v ∧ ∀ c ∈ R, ¬G.Adj v c))

/-- Each vertex has at least one choice under the fixed-center rule. -/
theorem center_choice_nonempty (G : SimpleGraph V) (R : Finset V) (v : V) :
    Nonempty {u : V // CenterChoice G R v u} := by
  classical
  by_cases h : v ∈ R
  · exact ⟨⟨v, fun _ => rfl, fun hn => (hn h).elim⟩⟩
  · by_cases he : ∃ c ∈ R, G.Adj v c
    · obtain ⟨c, hc, hadj⟩ := he
      exact ⟨⟨c, fun hc' => (h hc').elim, fun _ => Or.inl ⟨hc, hadj⟩⟩⟩
    · exact ⟨⟨v, fun _ => rfl, fun _ => Or.inr ⟨rfl, fun c hc ha => he ⟨c, hc, ha⟩⟩⟩⟩

/-- Turn a pointwise selection of permitted representatives into a star assignment. -/
def assignmentOfChoices (R : Finset V) (choice : (v : V) → {u : V // CenterChoice G R v u}) :
    Assignment G where
  centers := R
  representative v := choice v
  fix_center v := (choice v).property.1
  assign_outside v := (choice v).property.2

/-- Under the fixed-center rule, global survival is exactly simultaneous pointwise safety. -/
theorem survives_iff_all_choices_safe (R : Finset V)
    (choice : (v : V) → {u : V // CenterChoice G R v u}) (shore : V → Bool) :
    (assignmentOfChoices R choice).Survives shore ↔
      ∀ v, shore (choice v).val = shore v := Iff.rfl

/-- A valid shore minimizes cut capacity among all nontrivial shores. -/
def IsMinCut (source target : E → V) (weight : E → ℕ) (shore : V → Bool) : Prop :=
  NontrivialShore shore ∧ ∀ other, NontrivialShore other →
    cutValue source target weight shore ≤ cutValue source target weight other

/-- On the survival event, the contracted graph attains the original minimum cut value. -/
theorem min_cut_survives (a : Assignment G) (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) (hmin : IsMinCut source target weight shore) (h : a.Survives shore) :
    let descended := shore ∘ (Subtype.val : a.Supervertex → V)
    IsMinCut (a.project ∘ source) (a.project ∘ target) weight descended ∧
      cutValue (a.project ∘ source) (a.project ∘ target) weight descended =
        cutValue source target weight shore := by
  dsimp only
  have hvalue := a.cutValue_survives source target weight shore h
  refine ⟨⟨?_, ?_⟩, hvalue⟩
  · intro b
    obtain ⟨v, hv⟩ := hmin.1 b
    exact ⟨a.project v, (h v).trans hv⟩
  · intro other ho
    rw [hvalue, a.cutValue_project]
    exact hmin.2 _ (Function.Surjective.comp ho a.project_surjective)

/-- An enumeration of the surviving representatives by fixed vertex labels. -/
noncomputable def representatives [Fintype V] (a : Assignment G) : Finset V := by
  classical
  exact Finset.univ.filter fun v => a.representative v = v

/-- Noncenters without any center neighbor remain as individual supervertices. -/
noncomputable def unattachedVertices [Fintype V] (a : Assignment G) : Finset V := by
  classical
  exact Finset.univ.filter a.Unattached

/-- Technique 2.1: count one supervertex per center and unattached noncenter. -/
theorem supervertex_count [Fintype V] (a : Assignment G) :
    (representatives a).card = a.centers.card + (unattachedVertices a).card := by
  classical
  have h : representatives a = a.centers ∪ unattachedVertices a := by
    ext v
    simp [representatives, unattachedVertices, a.fixed_iff]
  rw [h, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun v hv hu =>
    (Finset.mem_filter.mp hu).2.1 hv

/-- Choosing independently and uniformly in nonempty finite choice sets yields the exact
probability product for avoiding the cut in Section 4.1 of [ApersEtAl22]. -/
theorem uniform_safe_probability [Fintype V] [DecidableEq V] {Choices : V → Type*}
    [∀ v, Fintype (Choices v)] (safe : (v : V) → Choices v → Prop)
    [∀ v a, Decidable (safe v a)] :
    (Fintype.card {f : (v : V) → Choices v // ∀ v, safe v (f v)} : ℝ) /
        Fintype.card ((v : V) → Choices v) =
      ∏ v, (Fintype.card {x : Choices v // safe v x} : ℝ) / Fintype.card (Choices v) := by
  let equiv : {f : (v : V) → Choices v // ∀ v, safe v (f v)} ≃
      ((v : V) → {x : Choices v // safe v x}) :=
    ⟨fun f v => ⟨f.val v, f.property v⟩, fun f => ⟨fun v => (f v).val, fun v => (f v).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr equiv, Fintype.card_pi, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- An exact cut backend supplies an answer and the number of original queries charged. -/
structure CutBackend (source target : E → V) (weight : E → ℕ) where
  response : (V → Bool) → ℕ
  charge : (V → Bool) → ℕ
  correct : ∀ shore, response shore = cutValue source target weight shore

/-- One query on a pullback shore gives the contracted cut response with the same charge. -/
def quotientCutBackend (a : Assignment G) {source target : E → V} {weight : E → ℕ}
    (backend : CutBackend source target weight) :
    CutBackend (a.project ∘ source) (a.project ∘ target) weight where
  response shore := backend.response (shore ∘ a.project)
  charge shore := backend.charge (shore ∘ a.project)
  correct shore := (backend.correct _).trans (a.cutValue_project source target weight shore).symm

/-- A supplied classical or quantum backend's measured neighborhood and incurred query count. -/
structure NeighborhoodBackend (G : SimpleGraph V) where
  neighbors : V → Finset V
  charge : V → ℕ
  correct : ∀ v u, u ∈ neighbors v ↔ G.Adj v u

/-- Center-neighborhood enumeration costs at most the number of centers times the single-call cap. -/
theorem center_neighborhood_budget (backend : NeighborhoodBackend G) (centers : Finset V)
    (cap : ℕ) (hcap : ∀ v ∈ centers, backend.charge v ≤ cap) :
    ∑ v ∈ centers, backend.charge v ≤ centers.card * cap := by
  calc
    ∑ v ∈ centers, backend.charge v ≤ ∑ _v ∈ centers, cap := Finset.sum_le_sum hcap
    _ = centers.card * cap := by simp

/-- The per-trial preservation probability guaranteed by Theorem 2.2 of [ApersEtAl22]. -/
noncomputable def guaranteedPreservation : ℝ := 2 / 3 ^ (13 : ℕ)

/-- The probability of at least one preservation event in independent trials. -/
def repeatPreservation (p : ℝ) (runs : ℕ) : ℝ := 1 - (1 - p) ^ runs

/-- At the guaranteed trial rate, 2,000 trials have success probability below one
in 300. This covers the printed budget at `n = 2^20` with base-two logarithms,
and any smaller budget, including the natural-logarithm convention. -/
theorem printed_repetitions_counterexample (runs : ℕ) (hruns : runs ≤ 2000) :
    repeatPreservation guaranteedPreservation runs < 1 / 300 := by
  have hb := one_add_mul_le_pow
    (a := -guaranteedPreservation) (by norm_num [guaranteedPreservation]) runs
  rw [← sub_eq_add_neg] at hb
  have hr : (runs : ℝ) ≤ 2000 := by exact_mod_cast hruns
  have hp : 0 ≤ guaranteedPreservation := by norm_num [guaranteedPreservation]
  have hcost := mul_le_mul_of_nonneg_right hr hp
  have hsmall : (2000 : ℝ) * guaranteedPreservation < 1 / 300 := by
    norm_num [guaranteedPreservation]
  unfold repeatPreservation
  linarith

/-- The natural-logarithm reading of Algorithm 4.9's budget at `2^20` also
fails to certify a constant success probability from the stated trial rate. -/
theorem natural_log_repetitions_counterexample :
    repeatPreservation guaranteedPreservation ⌈100 * Real.log (2 ^ (20 : ℕ))⌉₊ <
      1 / 300 := by
  apply printed_repetitions_counterexample
  apply Nat.ceil_le.mpr
  rw [Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith

/-- At least `ceil((3^13 / 2) * log n)` independent trials suffice for
failure at most `1/n`, using only the lower bound in Theorem 2.2.
This is an amplification guarantee in the independent-trial model. -/
theorem corrected_repetitions_success (n p : ℝ) (hn : 0 < n)
    (hp : guaranteedPreservation ≤ p) (hp' : p ≤ 1) :
    1 - 1 / n ≤
      repeatPreservation p ⌈((3 : ℝ) ^ (13 : ℕ) / 2) * Real.log n⌉₊ := by
  let runs := ⌈((3 : ℝ) ^ (13 : ℕ) / 2) * Real.log n⌉₊
  have hceil := Nat.le_ceil (((3 : ℝ) ^ (13 : ℕ) / 2) * Real.log n)
  have hpositive : 0 ≤ guaranteedPreservation := by norm_num [guaranteedPreservation]
  have hscale : ((3 : ℝ) ^ (13 : ℕ) / 2) * guaranteedPreservation = 1 := by
    norm_num [guaranteedPreservation]
  have hbudget : Real.log n ≤ (runs : ℝ) * p := calc
    _ = (((3 : ℝ) ^ (13 : ℕ) / 2) * Real.log n) * guaranteedPreservation := by
      rw [mul_comm _ (Real.log n), mul_assoc, hscale, mul_one]
    _ ≤ (runs : ℝ) * guaranteedPreservation :=
      mul_le_mul_of_nonneg_right hceil hpositive
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  have hsingle : 1 - p ≤ Real.exp (-p) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  have hfailure : (1 - p) ^ runs ≤ 1 / n := calc
    _ ≤ (Real.exp (-p)) ^ runs := pow_le_pow_left₀ (sub_nonneg.mpr hp') hsingle runs
    _ = Real.exp (-(runs : ℝ) * p) := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]
    _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / n := by rw [Real.exp_neg, Real.exp_log hn, one_div]
  exact sub_le_sub_left hfailure 1

end Qatlib.Papers.StarCut22.FixedCenters
