/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HiddenLinear02.Quantum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical adaptive queries to a permuted linear form

For [deBeaudrapCleveWatrous2002], Theorem 3, the labels and slope are independently
uniform. A collision-free branch can exclude at most one slope per pair of distinct
queries. Replay under a relabeling gives a counting argument that applies even when
queries depend on past answers. The remaining guess accounts for one further slope.

[Locked preprint](https://arxiv.org/abs/quant-ph/0011065v2)
-/

namespace Qatlib.Papers.HiddenLinear02.Classical

open Quantum
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A fixed-budget deterministic strategy. Its next query sees the strict prefix of the
answers, and every branch uses distinct query points. -/
structure Strategy (F : Type*) (k : ℕ) where
  /-- The query at each step, expressed as a function on transcripts. -/
  query : (Fin k → F) → Fin k → F × F
  /-- The returned slope after observing the answers. -/
  guess : (Fin k → F) → F
  /-- Future answers have no effect on the current query. -/
  causal : ∀ u v i, (∀ j, j < i → u j = v j) → query u i = query v i
  /-- A repeated query can be replaced by reading its previous answer. -/
  distinct : ∀ u, Function.Injective (query u)

/-- A transcript agrees with the real answers to the strategy's successive queries. -/
def Consistent {k : ℕ} (A : Strategy F k) (s : F) (π : Equiv.Perm F)
    (u : Fin k → F) : Prop :=
  ∀ i, u i = π (linearForm s (A.query u i))

/-- Success on the input consisting of the slope and the oracle permutation. -/
def Successful {k : ℕ} (A : Strategy F k) (p : F × Equiv.Perm F) : Prop :=
  ∃ u, Consistent A p.1 p.2 u ∧ A.guess u = p.1

/-- A causal strategy has at most one consistent transcript on any real input. -/
theorem consistent_unique {k : ℕ} (A : Strategy F k) (s : F) (π : Equiv.Perm F)
    {u v : Fin k → F} (hu : Consistent A s π u) (hv : Consistent A s π v) : u = v := by
  funext i
  induction i using WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) with
  | h i ih => rw [hu i, hv i, A.causal u v i ih]

/-- A consistent transcript exists, by recursion on the query number. -/
theorem consistent_exists {k : ℕ} (A : Strategy F k) (s : F) (π : Equiv.Perm F) :
    ∃ u, Consistent A s π u := by
  let answer (i : Fin k) (past : ∀ j : Fin k, j.val < i.val → F) : F :=
    π (linearForm s (A.query (fun j => if h : j.val < i.val then past j h else 0) i))
  let wf : WellFounded (fun i j : Fin k => i.val < j.val) :=
    InvImage.wf Fin.val Nat.lt_wfRel.wf
  let u := wf.fix answer
  refine ⟨u, fun i => ?_⟩
  change wf.fix answer i = _
  rw [WellFounded.fix_eq]
  apply congrArg (fun p => π (linearForm s p))
  apply A.causal
  intro j hj
  exact dite_eq_left (show j.val < i.val from hj)

/-- Distinct query points with the same first coordinate never collide. A collision
of other points fixes the slope by division in the field. -/
theorem collision_slope {s : F} {p q : F × F} (hne : p ≠ q)
    (h : linearForm s p = linearForm s q) :
    p.1 ≠ q.1 ∧ s = (p.2 - q.2) / (q.1 - p.1) := by
  have hx : p.1 ≠ q.1 := by
    intro he
    have he' : p.2 + s * q.1 = q.2 + s * q.1 := by
      simpa only [linearForm, he] using h
    exact hne (Prod.ext he (add_right_cancel he'))
  refine ⟨hx, (eq_div_iff (sub_ne_zero.mpr hx.symm)).2 ?_⟩
  have h' : p.2 + s * p.1 = q.2 + s * q.1 := h
  linear_combination -h'

variable [Fintype F]

omit [Field F] in
/-- If no projected query points collide, a permutation of the field can map prescribed
distinct inputs to all the projected query points at once. -/
private theorem exists_relabeling {k : ℕ} (e : Fin k ↪ F) (x : Fin k → F)
    (hx : Function.Injective x) : ∃ τ : Equiv.Perm F, ∀ i, τ (e i) = x i := by
  classical
  let f (a : F) : F := if h : a ∈ Set.range e then x (Classical.choose h) else a
  have hf (i : Fin k) : f (e i) = x i := by
    have he : e i ∈ Set.range e := ⟨i, rfl⟩
    exact (dite_eq_left he).trans (congrArg x (e.injective (Classical.choose_spec he)))
  have hmaps : (Set.range e).MapsTo f (Finset.univ : Finset F) := fun _ _ => Finset.mem_univ _
  have hinj : (Set.range e).InjOn f := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hf, hf] at h
    exact congrArg e (hx h)
  obtain ⟨τ, hτ⟩ := hmaps.exists_equiv_extend_of_card_eq (by simp) hinj
  let univEquiv : (Finset.univ : Finset F) ≃ F :=
    ⟨Subtype.val, fun a => ⟨a, Finset.mem_univ a⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨τ.trans univEquiv, fun i => (hτ _ ⟨i, rfl⟩).trans (hf i)⟩

/-- A synthetic transcript lists distinct labels in the order given by a seed permutation. -/
def synthetic {k : ℕ} (e : Fin k ↪ F) (π : Equiv.Perm F) : Fin k → F := π ∘ e

/-- In a synthetic run, an exceptional slope either causes a collision or is the final guess. -/
def Exceptional {k : ℕ} (A : Strategy F k) (e : Fin k ↪ F) (π : Equiv.Perm F)
    (s : F) : Prop :=
  ¬ Function.Injective (fun i => linearForm s (A.query (synthetic e π) i)) ∨
    A.guess (synthetic e π) = s

/-- One slope per unordered query pair can cause a collision, and the final
guess accounts for at most one additional exceptional slope. -/
theorem exceptional_pair_card_le {k : ℕ} (A : Strategy F k) (e : Fin k ↪ F)
    (π : Equiv.Perm F) : Nat.card {s // Exceptional A e π s} ≤ k.choose 2 + 1 := by
  classical
  let u := synthetic e π
  let ratio (ij : Fin k × Fin k) : F :=
    ((A.query u ij.1).2 - (A.query u ij.2).2) / ((A.query u ij.2).1 - (A.query u ij.1).1)
  let indices := (Finset.univ.product Finset.univ : Finset (Fin k × Fin k)).filter
    (fun ij => ij.1 < ij.2)
  let candidates := indices.image ratio
  let bad : Finset F := Finset.univ.filter (Exceptional A e π)
  have hsub : bad ⊆ insert (A.guess u) candidates := by
    intro s hs
    rcases (Finset.mem_filter.mp (show s ∈ Finset.univ.filter (Exceptional A e π) from hs)).2
      with h | h
    · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp h
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨(i, j), by simp [indices, hlt],
          (collision_slope ((A.distinct u).ne hij) he).2.symm⟩
      · exact ⟨(j, i), by simp [indices, hlt],
          (collision_slope ((A.distinct u).ne hij.symm) he.symm).2.symm⟩
    · exact Finset.mem_insert.mpr (Or.inl h.symm)
  have hcard : indices.card = k.choose 2 := by
    simpa only [indices, Finset.product_eq_sprod, Finset.card_univ, Fintype.card_fin] using
      Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_image_le (s := indices) (f := ratio)).trans_eq hcard) 1))

/-- The exceptional slopes are also bounded by the coarser square of the query budget
plus one possible final guess. -/
theorem exceptional_card_le {k : ℕ} (A : Strategy F k) (e : Fin k ↪ F) (π : Equiv.Perm F) :
    Nat.card {s // Exceptional A e π s} ≤ k ^ 2 + 1 :=
  (exceptional_pair_card_le A e π).trans (Nat.add_le_add_right (Nat.choose_le_pow k 2) 1)

/-- Every nonexceptional synthetic run yields a real failing input. This replay is injective:
the unique transcript of the real run recovers the relabeling used to build its oracle. -/
private noncomputable def replayFailure {k : ℕ} (A : Strategy F k) (e : Fin k ↪ F) :
    {p : F × Equiv.Perm F // ¬ Exceptional A e p.2 p.1} ↪
      {p : F × Equiv.Perm F // ¬ Successful A p} := by
  classical
  have hgood (p : {p : F × Equiv.Perm F // ¬ Exceptional A e p.2 p.1}) :
      let u := synthetic e p.val.2
      Function.Injective (fun i => linearForm p.val.1 (A.query u i)) ∧
        A.guess u ≠ p.val.1 := by
    simpa only [Exceptional, not_or, not_not] using p.property
  let τ (s : F) (u : Fin k → F)
      (h : Function.Injective (fun i => linearForm s (A.query u i))) : Equiv.Perm F :=
    (exists_relabeling e _ h).choose
  have hτ (s : F) (u : Fin k → F) (h : Function.Injective (fun i => linearForm s (A.query u i)))
      (i : Fin k) : τ s u h (e i) = linearForm s (A.query u i) :=
    (exists_relabeling e _ h).choose_spec i
  let ρ (p : {p : F × Equiv.Perm F // ¬ Exceptional A e p.2 p.1}) : Equiv.Perm F :=
    (τ p.val.1 (synthetic e p.val.2) (hgood p).1).symm.trans p.val.2
  have hrun (p : {p : F × Equiv.Perm F // ¬ Exceptional A e p.2 p.1}) :
      Consistent A p.val.1 (ρ p) (synthetic e p.val.2) := by
    intro i
    change p.val.2 (e i) = p.val.2
      ((τ p.val.1 (synthetic e p.val.2) (hgood p).1).symm
        (linearForm p.val.1 (A.query (synthetic e p.val.2) i)))
    rw [← hτ p.val.1 (synthetic e p.val.2) (hgood p).1 i, Equiv.symm_apply_apply]
  refine ⟨fun p => ⟨(p.val.1, ρ p), ?_⟩, ?_⟩
  · rintro ⟨v, hv, hvGuess⟩
    exact (hgood p).2 ((consistent_unique A _ _ hv (hrun p)) ▸ hvGuess)
  · intro p q hpq
    have hs : p.val.1 = q.val.1 := congrArg (fun t => t.val.1) hpq
    have hρ : ρ p = ρ q := congrArg (fun t => t.val.2) hpq
    have hp := hrun p
    rw [hs, hρ] at hp
    have hu := consistent_unique A _ _ hp (hrun q)
    have ht : τ p.val.1 (synthetic e p.val.2) (hgood p).1 =
        τ q.val.1 (synthetic e q.val.2) (hgood q).1 := by
      congr
      exact (hgood p).1
    have hπ : p.val.2 = q.val.2 := by
      ext x
      have h := congrArg (fun r : Equiv.Perm F =>
        r (τ p.val.1 (synthetic e p.val.2) (hgood p).1 x)) hρ
      simpa only [ρ, Equiv.trans_apply, ← ht, Equiv.symm_apply_apply] using h
    exact Subtype.ext (Prod.ext hs hπ)

/-- Replay bounds successful inputs by the number of permutations times the number
of unordered query pairs plus one final guess, even for adaptive strategies. -/
theorem successful_pair_card_le {k : ℕ} (A : Strategy F k) (hk : k ≤ Fintype.card F) :
    Nat.card {p // Successful A p} ≤ (k.choose 2 + 1) * Nat.card (Equiv.Perm F) := by
  classical
  let e : Fin k ↪ F := (Fin.castLEEmb hk).trans (Fintype.equivFin F).symm.toEmbedding
  let bad (p : F × Equiv.Perm F) := Exceptional A e p.2 p.1
  let ok (p : F × Equiv.Perm F) := Successful A p
  have hfail := Fintype.card_le_of_embedding (replayFailure A e)
  change Fintype.card {p // ¬ bad p} ≤ Fintype.card {p // ¬ ok p} at hfail
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at hfail
  have hb := Fintype.card_subtype_le bad
  have hs := Fintype.card_subtype_le ok
  have hcount : Fintype.card {p // ok p} ≤ Fintype.card {p // bad p} := by omega
  let rearrange : {p // bad p} ≃ Σ π : Equiv.Perm F, {s // Exceptional A e π s} :=
    ⟨fun p => ⟨p.val.2, p.val.1, p.property⟩, fun p => ⟨(p.2.val, p.1), p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsum : Fintype.card {p // bad p} ≤ (k.choose 2 + 1) * Fintype.card (Equiv.Perm F) := by
    rw [Fintype.card_congr rearrange, Fintype.card_sigma, mul_comm]
    calc
      _ ≤ ∑ _π : Equiv.Perm F, (k.choose 2 + 1) := by
        apply Finset.sum_le_sum
        intro π _
        simpa only [Nat.card_eq_fintype_card] using exceptional_pair_card_le A e π
      _ = _ := by simp
  simpa only [Nat.card_eq_fintype_card] using hcount.trans hsum

/-- A square-budget form of the adaptive counting bound includes the final guess. -/
theorem successful_card_le {k : ℕ} (A : Strategy F k) (hk : k ≤ Fintype.card F) :
    Nat.card {p // Successful A p} ≤ (k ^ 2 + 1) * Nat.card (Equiv.Perm F) :=
  (successful_pair_card_le A hk).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.choose_le_pow k 2) 1))

/-- The average success fraction under independent, uniform slope and permutation is at most
((k^2+1)/|F|). -/
theorem uniform_success_le {k : ℕ} (A : Strategy F k) (hk : k ≤ Fintype.card F) :
    (Nat.card {p // Successful A p} : ℝ) / Nat.card (F × Equiv.Perm F) ≤
      ((k : ℝ) ^ 2 + 1) / Fintype.card F := by
  classical
  have hπ : (0 : ℝ) < Nat.card (Equiv.Perm F) := by
    exact Nat.cast_pos.mpr (Nat.card_pos (α := Equiv.Perm F))
  have hc : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have h := successful_card_le A hk
  rw [Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card (α := F),
    mul_comm (Fintype.card F : ℝ), ← div_div]
  apply (div_le_div_iff_of_pos_right hc).2
  apply (div_le_iff₀ hπ).2
  exact_mod_cast h

/-- A randomized algorithm is a mixture of fixed-budget strategies. Its average
success obeys the same upper bound under uniform inputs. -/
theorem randomized_uniform_success_le {k : ℕ} {R : Type*} [Fintype R]
    (A : R → Strategy F k) (hk : k ≤ Fintype.card F) (weight : R → ℝ)
    (hnonneg : ∀ r, 0 ≤ weight r) (htotal : ∑ r, weight r = 1) :
    (∑ r, weight r * ((Nat.card {p // Successful (A r) p} : ℝ) /
      Nat.card (F × Equiv.Perm F))) ≤ ((k : ℝ) ^ 2 + 1) / Fintype.card F := by
  calc
    _ ≤ ∑ r, weight r * (((k : ℝ) ^ 2 + 1) / Fintype.card F) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (uniform_success_le (A r) hk) (hnonneg r)
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

/-- Average success at least one half requires (2(k^2+1) ≥ |F|). This gives the
square-root lower bound and applies in particular to worst-case bounded error. -/
theorem randomized_half_success_query_bound {k : ℕ} {R : Type*} [Fintype R]
    (A : R → Strategy F k) (weight : R → ℝ) (hnonneg : ∀ r, 0 ≤ weight r)
    (htotal : ∑ r, weight r = 1)
    (hsucc : 1 / 2 ≤ ∑ r, weight r * ((Nat.card {p // Successful (A r) p} : ℝ) /
      Nat.card (F × Equiv.Perm F))) :
    Fintype.card F ≤ 2 * (k ^ 2 + 1) := by
  by_cases hk : k ≤ Fintype.card F
  · have hc : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have h := (le_div_iff₀ hc).mp (hsucc.trans (randomized_uniform_success_le A hk weight
      hnonneg htotal))
    exact_mod_cast (show (Fintype.card F : ℝ) ≤ 2 * ((k : ℝ) ^ 2 + 1) by linarith)
  · have h := Nat.le_succ_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hk))
    nlinarith

/-- The numerator sum in Equation (6) is `queries * (queries + 1)`.
For positive budgets the displayed square is smaller by a factor of
`(queries + 1) / queries`. -/
theorem collision_numerator_sum (queries : ℕ) :
    (∑ i ∈ Finset.range queries, 2 * (i + 1)) = queries * (queries + 1) := by
  induction queries with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- For one query, the left side of Equation (6) is strictly larger than
the printed right side whenever its common denominator is positive. -/
theorem printed_collision_bound_fails_at_one (q : ℝ) (hq : 1 < 2 * q) :
    1 / (2 * q - 1) < 2 / (2 * q - 1) :=
  div_lt_div_of_pos_right one_lt_two (sub_pos.mpr hq)

end Qatlib.Papers.HiddenLinear02.Classical
