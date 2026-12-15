/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.Influence26.QuerySimulation.HeavyAddressSearch
public import Qatlib.Concepts.Search.Walks.WalkSearch.MainResults.AdaptiveTapeUnionBound
import Mathlib.Tactic

/-!
# Independent randomness across adaptive heavy-address search levels

[BlancDocterStrassleTan2026], Proposition 10.6. A fixed prefix estimator can reuse a
seed throughout one frontier. A fresh independent seed at the next height is independent
of the prefixes selected from the preceding replies. The resulting failure bound charges
only the bounded frontier at each height.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.HeavySearch
open Qatlib.Concepts.WalkSearch.MainResults (adaptiveTapeGood adaptiveTape_bad_card_bound)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {X : Type}

/-- A total tape index, equal to the requested height whenever the search can visit it. -/
def heightIndex (m h : ℕ) : Fin (m+1) := ⟨min h m, by omega⟩

/-- An estimator for the actual recursive search, with a separate random seed at each height. -/
def heightEstimator (m : ℕ) (E : X → ℕ → List Bool → ℚ) (t : Fin (m+1) → X) :
    ℕ → List Bool → ℚ := fun h => E (t (heightIndex m h)) h

/-- The list returned by a search is sound at half-threshold and complete at threshold. -/
def HeavyListCorrect (w : List Bool → ℝ) (τ : ℚ) (m : ℕ) (answer : List (List Bool)) : Prop :=
  (∀ j ∈ answer, (τ:ℝ)/2 ≤ w j) ∧
    ∀ j : List Bool, j.length = m → (τ:ℝ) ≤ w j → j ∈ answer

/-- The algorithm processes the current height first and then all smaller heights. -/
private def levels (m : ℕ) : ℕ → List (Fin (m+1))
  | 0 => [heightIndex m 0]
  | h+1 => heightIndex m (h+1) :: levels m h

/-- All sampled levels lie below the starting height; at most m they are distinct. -/
private theorem levels_properties (m h : ℕ) (hm : h ≤ m) :
    (levels m h).length = h+1 ∧ (∀ a ∈ levels m h, a.val ≤ h) ∧ (levels m h).Nodup := by
  induction h with
  | zero => simp [levels,heightIndex]
  | succ h ih =>
    obtain ⟨len,small,nd⟩ := ih (by omega)
    have here : (heightIndex m (h+1)).val = h+1 := Nat.min_eq_left hm
    have fresh : heightIndex m (h+1) ∉ levels m h := by
      intro mem
      have clash := small _ mem
      omega
    refine ⟨by simp [levels,len], ?_, List.nodup_cons.mpr ⟨fresh,nd⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact here.le
    · exact (small a ha).trans (Nat.le_succ _)

/-- The next state depends only on the currently inspected frontier and the current seed. -/
private def nextFrontier {m : ℕ} (E : X → ℕ → List Bool → ℚ) (τ : ℚ) (cap : ℕ)
    (a : Fin (m+1)) (ps : List (List Bool)) (z : X) : List (List Bool) :=
  let live := keep (E z) τ a.val ps
  if live.length ≤ cap then children live else []

/-- The local estimator guarantee on a given height and prefix. -/
private def Accurate (E : X → ℕ → List Bool → ℚ) (w : List Bool → ℝ) (τ : ℚ)
    (h : ℕ) (p : List Bool) (z : X) : Prop :=
  |(E z h p:ℝ) - mass w h p| ≤ (τ:ℝ)/4

/-- At a reachable frontier the seed must work on each prefix in that frontier. -/
private def BatchCorrect {m : ℕ} (E : X → ℕ → List Bool → ℚ) (w : List Bool → ℝ)
    (τ : ℚ) (cap : ℕ) (a : Fin (m+1)) (ps : List (List Bool)) (z : X) : Prop :=
  ps.length ≤ 1+2*cap → ∀ p ∈ ps, p.length+a.val=m → Accurate E w τ a.val p z

/-- A count union over a finite list allows full dependence among all events on one seed. -/
private theorem bad_list_card [Fintype X] (P : List Bool → X → Prop) (B : ℕ)
    (bound : ∀ p, (Finset.univ.filter (fun z : X => ¬P p z)).card ≤ B)
    (ps : List (List Bool)) :
    (Finset.univ.filter (fun z : X => ¬∀ p ∈ ps, P p z)).card ≤ ps.length*B := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have eq : Finset.univ.filter (fun z : X => ¬∀ q ∈ p::ps, P q z) =
        (Finset.univ.filter (fun z : X => ¬P p z)) ∪
        (Finset.univ.filter (fun z : X => ¬∀ q ∈ ps, P q z)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        List.forall_mem_cons, not_and_or]
    rw [eq]
    have h := (Finset.card_union_le _ _).trans (Nat.add_le_add (bound p) ih)
    simpa [Nat.succ_mul, Nat.add_comm] using h

/-- A single capped frontier costs at most one plus twice the cap in individual error budgets. -/
private theorem batch_bad_card [Fintype X] {m cap B : ℕ} (E : X → ℕ → List Bool → ℚ)
    (w : List Bool → ℝ) (τ : ℚ)
    (bound : ∀ (a : Fin (m+1)) (p : List Bool), p.length+a.val=m →
      (Finset.univ.filter (fun z : X => ¬Accurate E w τ a.val p z)).card ≤ B)
    (a : Fin (m+1)) (ps : List (List Bool)) :
    (Finset.univ.filter (fun z : X => ¬BatchCorrect E w τ cap a ps z)).card ≤ (1+2*cap)*B := by
  by_cases reachable : ps.length ≤ 1+2*cap
  · let P := fun (p : List Bool) (z : X) => p.length+a.val=m → Accurate E w τ a.val p z
    have each (p : List Bool) : (Finset.univ.filter (fun z : X => ¬P p z)).card ≤ B := by
      by_cases h : p.length+a.val=m
      · simpa [P,h] using bound a p h
      · simp [P,h]
    have h := (bad_list_card P B (fun p => by
      convert each p using 1; congr 1; ext z; simp) ps).trans (Nat.mul_le_mul_right B reachable)
    simpa [BatchCorrect, P, reachable] using h
  · simp [BatchCorrect, reachable]

/-- A well-formed frontier identifies the remaining height of each of its prefixes. -/
private theorem accurate_on_current {m cap : ℕ} {E : X → ℕ → List Bool → ℚ}
    {w : List Bool → ℝ} {τ : ℚ} {t : Fin (m+1) → X} (k : ℕ) (hk : k ≤ m)
    {ps : List (List Bool)} (wk : ∀ p ∈ ps, p.length+k=m) (size : ps.length ≤ 1+2*cap)
    (ok : BatchCorrect E w τ cap (heightIndex m k) ps (t (heightIndex m k))) :
    ∀ p ∈ ps, Accurate E w τ (m-p.length) p (t (heightIndex m (m-p.length))) := by
  intro p mem
  have eq := wk p mem
  have hv : (heightIndex m k).val=k := Nat.min_eq_left hk
  rw [show m-p.length=k by omega]
  simpa only [hv] using ok size p mem (by simpa only [hv] using eq)

/-- The correctness events along the tape imply accuracy at each prefix of the actual trace. -/
private theorem good_tape_trace {m cap : ℕ} (E : X → ℕ → List Bool → ℚ) (w : List Bool → ℝ)
    (τ : ℚ) (t : Fin (m+1) → X) (h : ℕ) (hm : h ≤ m) (ps : List (List Bool))
    (width : ∀ p ∈ ps, p.length+h=m) (size : ps.length ≤ 1+2*cap)
    (good : adaptiveTapeGood (nextFrontier E τ cap) (BatchCorrect E w τ cap) (levels m h) ps t) :
    ∀ p ∈ (search (heightEstimator m E t) τ cap h ps).2,
      Accurate E w τ (m-p.length) p (t (heightIndex m (m-p.length))) := by
  induction h generalizing ps with
  | zero =>
    exact accurate_on_current (t := t) 0 hm width size good.1
  | succ h ih =>
    let i := heightIndex m (h+1)
    let live := keep (heightEstimator m E t) τ (h+1) ps
    have here := accurate_on_current (t := t) (h+1) hm width size good.1
    have hv : i.val = h+1 := Nat.min_eq_left hm
    by_cases hc : live.length ≤ cap
    · have step : nextFrontier E τ cap i ps (t i) = children live := by
        simp only [nextFrontier, hv]
        change (if live.length ≤ cap then children live else []) = children live
        exact ite_eq_left hc
      have tail := good.2
      change adaptiveTapeGood _ _ (levels m h) (nextFrontier E τ cap i ps (t i)) t at tail
      rw [step] at tail
      have fromParent (q : List Bool) (mem : q ∈ live) : q.length=m-(h+1) := by
        have hh := width q (List.mem_filter.mp mem).1
        omega
      have width' (p : List Bool) (mem : p ∈ children live) : p.length+h=m := by
        have hh := children_width live (m-(h+1)) fromParent p mem
        omega
      have size' : (children live).length ≤ 1+2*cap := by rw [children_length]; omega
      have acc := ih (by omega) (children live) width' size' tail
      intro p mem
      change p ∈ (if live.length ≤ cap then
        ((search (heightEstimator m E t) τ cap h (children live)).1,
          ps ++ (search (heightEstimator m E t) τ cap h (children live)).2) else ([],ps)).2 at mem
      rw [ite_eq_left hc] at mem
      exact (List.mem_append.mp mem).elim (here p) (acc p)
    · intro p mem
      have hp : p∈ps := by
        simpa only [search, show ¬(keep (heightEstimator m E t) τ (h+1) ps).length≤cap from hc,
          ite_false] using mem
      exact here p hp

/-- For uniform independent level seeds, a fixed-prefix per-seed failure rate at most η
implies joint soundness and completeness except with probability at most
`(m+1)(1+2 cap)η`. The guarantee is needed only on valid height/prefix pairs. -/
theorem adaptive_heavy_search_failure [Fintype X] [Nonempty X]
    (E : X → ℕ → List Bool → ℚ) (w : List Bool → ℝ) (τ : ℚ) (m cap : ℕ)
    (hτ : 0<(τ:ℝ)) (hw : ∀ p, 0≤w p) (hm : mass w m []≤cap*((τ:ℝ)/2))
    (η : ℝ) (hη : 0≤η)
    (herr : ∀ (a : Fin (m+1)) (p : List Bool), p.length+a.val=m →
      ((Finset.univ.filter (fun z : X =>
        ¬(|(E z a.val p:ℝ)-mass w a.val p|≤(τ:ℝ)/4))).card:ℝ) / Fintype.card X ≤ η) :
    ((Finset.univ.filter (fun t : Fin (m+1) → X =>
      ¬HeavyListCorrect w τ m (search (heightEstimator m E t) τ cap m [[]]).1)).card:ℝ) /
        Fintype.card (Fin (m+1) → X) ≤ ((m+1)*(1+2*cap):ℕ)*η := by
  let B := ⌊η * Fintype.card X⌋₊
  have xPos : 0 < (Fintype.card X:ℝ) := by positivity
  have localBound (a : Fin (m+1)) (p : List Bool) (valid : p.length+a.val=m) :
      (Finset.univ.filter (fun z : X => ¬Accurate E w τ a.val p z)).card ≤ B :=
    Nat.le_floor ((div_le_iff₀ xPos).mp (herr a p valid))
  let bad := Finset.univ.filter (fun t : Fin (m+1) → X =>
    ¬HeavyListCorrect w τ m (search (heightEstimator m E t) τ cap m [[]]).1)
  have sub : bad ⊆ Finset.univ.filter (fun t : Fin (m+1) → X =>
      ¬adaptiveTapeGood (nextFrontier E τ cap) (BatchCorrect E w τ cap) (levels m m) [[]] t) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun good => (Finset.mem_filter.mp ht).2 ?_⟩
    have trace := good_tape_trace E w τ t m le_rfl [[]] (by simp) (by simp) good
    exact (find_heavy_on_trace (heightEstimator m E t) τ m cap w hτ hw hm trace).2.2
  obtain ⟨len,_,nd⟩ := levels_properties m m le_rfl
  have count := adaptiveTape_bad_card_bound (nextFrontier E τ cap) (BatchCorrect E w τ cap)
    (Fintype.card X) ((1+2*cap)*B)
    (fun a ps => Nat.mul_le_mul_right _ (batch_bad_card E w τ localBound a ps)) (levels m m) nd [[]]
  have hnat := (Nat.mul_le_mul_right (Fintype.card X) (Finset.card_le_card sub)).trans count
  rw [len] at hnat
  let M := (m+1)*(1+2*cap)
  have eventBound : (bad.card:ℝ)*(Fintype.card X:ℝ) ≤ (M:ℝ)*(B:ℝ)*(Fintype.card (Fin (m+1) → X):ℝ) := by
    dsimp only [M]
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hnat :
      bad.card * Fintype.card X ≤ ((m+1)*(1+2*cap))*B*Fintype.card (Fin (m+1) → X))
  have roundBudget : (B:ℝ) ≤ η * Fintype.card X := Nat.floor_le (mul_nonneg hη xPos.le)
  change (bad.card:ℝ) / Fintype.card (Fin (m+1) → X) ≤ (M:ℝ)*η
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ xPos
  calc
    _ ≤ (M:ℝ)*(B:ℝ)*Fintype.card (Fin (m+1) → X) := eventBound
    _ ≤ (M:ℝ)*(η * Fintype.card X)*Fintype.card (Fin (m+1) → X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left roundBudget (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

end Qatlib.Papers.Influence26.OracleCompletion.HeavySearch
