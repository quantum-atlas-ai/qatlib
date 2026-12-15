/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.Primitives.VerifiedReductions
public import Qatlib.Concepts.Search.Walks.WalkSearch.WalkAlgorithms.MonotoneCertificateCor3
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Qatlib.Concepts.Search.Walks.WalkSearch.WalkAlgorithms.Th5NumericPolylogQuan
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Reading a full subgraph copy from a walk candidate

[MagniezSanthaSzegedy2007], Theorem 5, separates the
search for a candidate from the final recovery of the full copy. For a candidate
tuple this module reads its internal adjacency and all incidences of that tuple
with the host vertices. The decoder finds a full injective copy from this table.
For fixed pattern size the final transcript is linear in the host size. The
collision search and its checker are supplied by the existing query contract.

[Fixed source](https://arxiv.org/abs/quant-ph/0310134v3).
-/

open Qatlib.Concepts.WalkSearch.WalkAlgorithms
open Qatlib.Concepts.WalkSearch.Primitives

namespace Qatlib.Papers.QTriangle03.WalkAlgorithms

variable {n k : ℕ}

/-- Internal candidate queries, both directions of the incidence queries, and host diagonals. -/
def candidateAddresses (K : Fin (k - 1) → Fin n) : List (Fin n × Fin n) :=
  (List.finRange (k - 1)).flatMap (fun i =>
    List.ofFn (fun j : Fin (k - 1) => (K i, K j))) ++
  (List.finRange n).flatMap (fun v =>
    (v, v) :: (List.ofFn (fun i : Fin (k - 1) => (K i, v)) ++
      List.ofFn (fun i : Fin (k - 1) => (v, K i))))

/-- Each address in the candidate transcript costs one adjacency query. -/
theorem candidate_addresses_length (K : Fin (k - 1) → Fin n) :
    (candidateAddresses K).length = (k - 1)^2 + n * (2 * (k - 1) + 1) := by
  simp [candidateAddresses, List.length_flatMap, List.map_const', pow_two, two_mul,
    Nat.add_comm]

/-- Candidate adjacency read directly from the list of addressed oracle replies. -/
def candidateTable (adj : Fin n → Fin n → Bool) (K : Fin (k - 1) → Fin n) :
    List ((Fin n × Fin n) × Bool) :=
  (candidateAddresses K).map (fun p => (p, adj p.1 p.2))

/-- A lookup uses only the recorded replies and treats an absent address as a missing edge. -/
def tableAdj (table : List ((Fin n × Fin n) × Bool)) (a b : Fin n) : Bool :=
  ((table.find? (fun e => e.1 == (a, b))).map Prod.snd).getD false

/-- Reading a recorded address returns the underlying oracle reply. -/
private theorem table_adj_eq_if_read (adj : Fin n → Fin n → Bool)
    (K : Fin (k - 1) → Fin n) (a b : Fin n) :
    tableAdj (candidateTable adj K) a b = if (a, b) ∈ candidateAddresses K then adj a b else false := by
  unfold tableAdj
  cases h : (candidateTable adj K).find? (fun e => e.1 == (a, b)) with
  | none =>
    have ha : (a, b) ∉ candidateAddresses K := by
      intro hm
      have ht : ((a, b), adj a b) ∈ candidateTable adj K := List.mem_map.mpr ⟨_, hm, rfl⟩
      exact (List.find?_eq_none.mp h _ ht) (by simp)
    simp [ha]
  | some e =>
    have he := List.find?_eq_some_iff_append.mp h
    obtain ⟨htest, pre, post, heq, _⟩ := he
    have hm : e ∈ candidateTable adj K := by rw [heq]; simp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have hpa : p = (a, b) := by simpa using htest
    subst p
    simp [hp]

/-- The transcript contains all addresses on the candidate and one additional vertex. -/
private theorem candidate_addresses_cover (K : Fin (k - 1) → Fin n)
    (v a b : Fin n)
    (ha : a = v ∨ ∃ i, a = K i) (hb : b = v ∨ ∃ j, b = K j) :
    (a, b) ∈ candidateAddresses K := by
  unfold candidateAddresses
  rcases ha with ha | ⟨i, ha⟩ <;> rcases hb with hb | ⟨j, hb⟩ <;> subst a <;> subst b
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange _, by simp⟩
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange _, ?_⟩
    simp only [List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange _, ?_⟩
    simp only [List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

/-- A copy extending the candidate sends every nondistinguished vertex into its tuple. -/
def ExtendsCandidate (H : OGraph k) (hv : Fin k) (K : Fin (k - 1) → Fin n)
    (adj : Fin n → Fin n → Bool) (σ : Fin k → Fin n) : Prop :=
  Function.Injective σ ∧ (∀ i, i ≠ hv → ∃ j, σ i = K j) ∧
    ∀ a b, (a, b) ∈ H.edges → adj (σ a) (σ b) = true

/-- Enumerate vertex assignments by prepending a host vertex to each smaller assignment. -/
def vertexAssignments : (k n : ℕ) → List (Fin k → Fin n)
  | 0, _ => [Fin.elim0]
  | k + 1, n => (List.finRange n).flatMap (fun v => (vertexAssignments k n).map (Fin.cons v))

/-- The enumeration includes every assignment of host vertices. -/
private theorem mem_vertex_assignments (σ : Fin k → Fin n) : σ ∈ vertexAssignments k n := by
  induction k with
  | zero =>
    have h : σ = Fin.elim0 := funext fun i => i.elim0
    simp [vertexAssignments, h]
  | succ k ih =>
    rw [vertexAssignments]
    exact List.mem_flatMap.mpr ⟨σ 0, List.mem_finRange _,
      List.mem_map.mpr ⟨Fin.tail σ, ih _, Fin.cons_self_tail _⟩⟩

/-- Checking a candidate extension uses only finite vertex and edge tests. -/
instance (H : OGraph k) (hv : Fin k) (K : Fin (k - 1) → Fin n)
    (adj : Fin n → Fin n → Bool) (σ : Fin k → Fin n) :
    Decidable (ExtendsCandidate H hv K adj σ) := by
  unfold ExtendsCandidate Function.Injective
  infer_instance

/-- Recover an embedding from a table of replies by enumerating vertex assignments. -/
def decodeCandidate (H : OGraph k) (hv : Fin k)
    (K : Fin (k - 1) → Fin n) (table : List ((Fin n × Fin n) × Bool)) :
    Option (Fin k → Fin n) :=
  (vertexAssignments k n).find? (fun σ => decide (ExtendsCandidate H hv K (tableAdj table) σ))

/-- The cached predicate agrees with the original oracle for extensions of the tuple. -/
private theorem cached_embedding_iff (H : OGraph k) (hv : Fin k)
    (K : Fin (k - 1) → Fin n) (adj : Fin n → Fin n → Bool) (σ : Fin k → Fin n) :
    ExtendsCandidate H hv K (tableAdj (candidateTable adj K)) σ ↔
      ExtendsCandidate H hv K adj σ := by
  unfold ExtendsCandidate
  refine and_congr_right fun _ => and_congr_right fun hcovered => ?_
  have hc (i : Fin k) : σ i = σ hv ∨ ∃ j, σ i = K j := by
    by_cases he : i = hv
    · exact Or.inl (congrArg σ he)
    · exact Or.inr (hcovered i he)
  have hread (a b : Fin k) :
      tableAdj (candidateTable adj K) (σ a) (σ b) = adj (σ a) (σ b) := by
    rw [table_adj_eq_if_read]
    simp only [candidate_addresses_cover K (σ hv) _ _ (hc a) (hc b), ite_true]
  simp only [hread]

/-- A genuine walk candidate yields a complete, edge-preserving injection after the readout. -/
theorem decode_candidate_of_marked (H : OGraph k) (hv : Fin k)
    (K : Fin (k - 1) → Fin n) (adj : Fin n → Fin n → Bool) (hK : hCandRel adj H hv K = true) :
    ∃ σ, decodeCandidate H hv K (candidateTable adj K) = some σ ∧ ExtendsCandidate H hv K adj σ := by
  classical
  obtain ⟨_, v, σ, hσ, _, hcovered, hedges⟩ := of_decide_eq_true hK
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    exact hσ i j hne hij
  have hex := (cached_embedding_iff H hv K adj σ).mpr ⟨hinj, hcovered, hedges⟩
  cases hr : decodeCandidate H hv K (candidateTable adj K) with
  | none =>
    rw [decodeCandidate] at hr
    exact False.elim ((List.find?_eq_none.mp hr σ (mem_vertex_assignments σ)) (decide_eq_true hex))
  | some f =>
    rw [decodeCandidate] at hr
    have hf := (List.find?_eq_some_iff_append.mp hr).1
    exact ⟨f, rfl, (cached_embedding_iff H hv K adj f).mp (of_decide_eq_true hf)⟩

/-- The walk candidate search followed by a full copy readout. The charge adds the
number of addressed adjacency queries to the collision solver's charge. -/
noncomputable def queryPatternCopy (adj : Fin n → Fin n → Bool) (H : OGraph k)
    (hv : Fin k) (kcs : KCollisionSolver) (r qH : ℕ) (ρ : kcs.seed) :
    Option (Fin k → Fin n) × ℕ :=
  let rel := hCandRel adj H hv
  let charge := kcs.cost r rel (r * r) r qH ρ
  match kcs.run r rel (r * r) r qH ρ with
  | none => (none, charge)
  | some K =>
    let table := candidateTable adj K
    (decodeCandidate H hv K table, charge + table.length)

/-- Every answer is a full copy and the readout preserves the walk's rejection event.
The additional adjacency cost is at most the length of one candidate reply table. -/
theorem query_pattern_copy_spec (adj : Fin n → Fin n → Bool) (H : OGraph k)
    (hv : Fin k) (kcs : KCollisionSolver) (r qH : ℕ) (ρ : kcs.seed) :
    (∀ σ, (queryPatternCopy adj H hv kcs r qH ρ).1 = some σ →
      PatternCopy H.edges (Finset.univ.filter (fun p => adj p.1 p.2 = true)) σ) ∧
    ((queryPatternCopy adj H hv kcs r qH ρ).1 = none ↔
      (hAlg adj H hv kcs r qH (fun _ => ρ)).1 = none) ∧
    (queryPatternCopy adj H hv kcs r qH ρ).2 ≤
      (hAlg adj H hv kcs r qH (fun _ => ρ)).2 + (k - 1)^2 + n * (2 * (k - 1) + 1) := by
  cases hr : kcs.run r (hCandRel adj H hv) (r * r) r qH ρ with
  | none => simp [queryPatternCopy, hAlg, hr, Nat.add_assoc]
  | some K =>
    have hK := kcs.sound r (hCandRel adj H hv) (r * r) r qH ρ hr
    obtain ⟨σ, hσ, hinj, _, hedges⟩ := decode_candidate_of_marked H hv K adj hK
    refine ⟨?_, ?_, ?_⟩
    · simp only [queryPatternCopy, hr, hσ, Option.some.injEq]
      rintro f rfl
      exact ⟨hinj, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedges p.1 p.2 hp⟩⟩
    · simp [queryPatternCopy, hAlg, hr, hK, hσ]
    · simp [queryPatternCopy, hAlg, hr, hK, candidateTable, candidate_addresses_length, Nat.add_assoc]

/-- Removing the distinguished vertex from an existing copy produces a marked candidate. -/
theorem exists_marked_candidate_of_pattern_copy (adj : Fin n → Fin n → Bool) (H : OGraph k)
    (hv : Fin k) (σ : Fin k → Fin n)
    (hσ : PatternCopy H.edges (Finset.univ.filter (fun p => adj p.1 p.2 = true)) σ) :
    ∃ K, hCandRel adj H hv K = true := by
  cases k with
  | zero => exact hv.elim0
  | succ k =>
    let K : Fin k → Fin n := σ ∘ hv.succAbove
    refine ⟨K, decide_eq_true ⟨?_, σ hv, σ, ?_, rfl, ?_, ?_⟩⟩
    · exact fun i j hne he => hne (Fin.succAbove_right_injective (hσ.1 he))
    · exact fun i j hne he => hne (hσ.1 he)
    · intro i hi
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, (congrArg σ hj).symm⟩
    · exact fun a b hab => (Finset.mem_filter.mp (hσ.2 (a, b) hab)).2

/-- With a positive failure exponent and an existing candidate, at least half of the finite
solver seeds produce a full copy. -/
theorem pattern_copy_failure_le_half (adj : Fin n → Fin n → Bool) (H : OGraph k)
    (hv : Fin k) (kcs : KCollisionSolver) (r qH : ℕ) (hn : 0 < n) (he : 1 ≤ kcs.cExp)
    (hw : PatternFound H.edges (Finset.univ.filter (fun p => adj p.1 p.2 = true))) :
    letI := kcs.seedFin
    (Finset.univ.filter (fun ρ => (queryPatternCopy adj H hv kcs r qH ρ).1 = none)).card * 2 ≤
      Fintype.card kcs.seed := by
  classical
  let := kcs.seedFin
  have hevent : ∀ ρ : kcs.seed, (queryPatternCopy adj H hv kcs r qH ρ).1 = none ↔
      (hAlg adj H hv kcs r qH (fun _ => ρ)).1 = none :=
    fun ρ => (query_pattern_copy_spec adj H hv kcs r qH ρ).2.1
  simp_rw [hevent]
  obtain ⟨σ, hσ⟩ := hw
  have h := hAlg_complete adj H hv kcs r qH (exists_marked_candidate_of_pattern_copy adj H hv σ hσ)
  have hb : 2 ≤ (n + 1)^kcs.cExp := calc
    2 ≤ (n + 1)^1 := by simpa using Nat.succ_le_succ hn
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) he
  exact (Nat.mul_le_mul_left _ hb).trans h

/-- A smaller host always rejects, because the output would require an injection
from the pattern vertices into the host vertices. -/
theorem pattern_copy_reject_of_small_host (adj : Fin n → Fin n → Bool) (H : OGraph k)
    (hv : Fin k) (kcs : KCollisionSolver) (r qH : ℕ) (ρ : kcs.seed) (hn : n < k) :
    (queryPatternCopy adj H hv kcs r qH ρ).1 = none := by
  cases hout : (queryPatternCopy adj H hv kcs r qH ρ).1 with
  | none => rfl
  | some σ =>
    have hs := (query_pattern_copy_spec adj H hv kcs r qH ρ).1 σ hout
    have hn' : k ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ hs.1
    omega

/-- For a fixed pattern size and bounded checker charge, the full-copy output has the
existing collision-stage bound plus its explicit linear-in-host-size readout. -/
theorem pattern_copy_numeric_bound (k : ℕ) (hk : 4 ≤ k) (kcs : KCollisionSolver)
    (hκ : 1 ≤ kcs.κ) (Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ (H : OGraph k) (hv : Fin k)
        (adj : Fin n → Fin n → Bool) (qH : ℕ), qH ≤ Q →
        ∃ r : ℕ, 1 ≤ r ∧ n^(k - 1) ≤ r^k ∧ (r - 1)^k < n^(k - 1) ∧
          ∀ ρ : kcs.seed, ((queryPatternCopy adj H hv kcs r qH ρ).2 : ℝ) ≤
            C * ((Nat.log 2 n + 2 : ℕ) : ℝ)^3 * (n : ℝ)^((2 : ℝ) - 2 / (k : ℝ)) +
              (((k - 1)^2 + n * (2 * (k - 1) + 1) : ℕ) : ℝ) := by
  obtain ⟨C, hC, hc⟩ := th5NumericPolylog_answer k hk kcs hκ Q
  refine ⟨C, hC, fun n hn H hv adj qH hq => ?_⟩
  obtain ⟨r, hr, hlow, hhigh, hb⟩ := hc n hn H hv adj qH hq
  refine ⟨r, hr, hlow, hhigh, fun ρ => ?_⟩
  have hs := (query_pattern_copy_spec adj H hv kcs r qH ρ).2.2
  have hs' : (queryPatternCopy adj H hv kcs r qH ρ).2 ≤
      (hAlg adj H hv kcs r qH (fun _ => ρ)).2 + ((k - 1)^2 + n * (2 * (k - 1) + 1)) := by
    simpa only [Nat.add_assoc] using hs
  have hreal := (Nat.cast_le (α := ℝ)).mpr hs'
  rw [Nat.cast_add] at hreal
  exact hreal.trans (add_le_add_left (hb (fun _ => ρ)) _)

end Qatlib.Papers.QTriangle03.WalkAlgorithms
