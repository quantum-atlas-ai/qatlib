/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Strings.StringAccess.Substrings
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact longest common substring from length tests

[LeGallSeddighin22], Section 3.1, uses binary search on attainable substring
lengths. A bounded search returns the last accepted length and the number
of verifier calls. For bounded-error tests on a finite seed space, a union
bound over the reference path controls the chance of a different result.
The small and large length cost expressions are both
bounded by `n^(5/6)` at the cube-root crossover. The verified length tests
and their costs must be supplied by the algorithms from Lemmas 3.1 and 3.2
of the [locked paper](https://arxiv.org/pdf/2010.12122v2).
-/

open Qatlib.Foundations.StringAccess.Substrings

namespace Qatlib.Papers.FineString22.LengthSearch

variable {α : Type*} {n m : ℕ}

/-- A length is attainable at some pair of starts. -/
def CommonLength (A : Word α n) (B : Word α m) (d : ℕ) : Prop :=
  ∃ (i : Start n) (j : Start m), MatchAt A B i j d

/-- A common substring supplies common substrings of every smaller length. -/
theorem commonLength_mono (A : Word α n) (B : Word α m) {d e : ℕ}
    (hle : d ≤ e) : CommonLength A B e → CommonLength A B d :=
  fun ⟨i, j, h⟩ => ⟨i, j, matchAt_mono A B i j hle h⟩

/-- Every attainable length fits in both complete words. -/
theorem commonLength_le (A : Word α n) (B : Word α m) {d : ℕ}
    (h : CommonLength A B d) : d ≤ min n m := by
  obtain ⟨i, j, h⟩ := h
  exact le_min (by have := h.1; omega) (by have := h.2.1; omega)

/-- Binary search with a certified maximum number of calls. The result includes the call count. -/
def search (ask : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then (lo, 0)
      else
        let mid := lo + (hi - lo) / 2
        let sub := if ask mid then search ask fuel mid hi else search ask fuel lo mid
        (sub.1, sub.2 + 1)

/-- Given a true lower endpoint, a false upper endpoint and enough fuel, the
result is accepted and its successor rejected, within the recorded call cap. -/
theorem search_spec (ask : ℕ → Bool) (fuel lo hi : ℕ) (horder : lo < hi)
    (hwidth : hi - lo ≤ 2 ^ fuel) (hlo : ask lo = true) (hhi : ask hi = false) :
    let out := search ask fuel lo hi
    lo ≤ out.1 ∧ out.1 < hi ∧ ask out.1 = true ∧ ask (out.1 + 1) = false ∧ out.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : lo + 1 = hi := by simp at hwidth; omega
    simp [search, hlo, he, hhi, horder]
  | succ fuel ih =>
    by_cases hshort : hi ≤ lo + 1
    · have he : lo + 1 = hi := by omega
      simp [search, hlo, he, hhi, horder]
    · let mid := lo + (hi - lo) / 2
      have hmidlo : lo < mid := by dsimp [mid]; omega
      have hmidhi : mid < hi := by dsimp [mid]; omega
      have hpow : hi - lo ≤ 2 ^ fuel * 2 := by simpa only [pow_succ] using hwidth
      have hleft : mid - lo ≤ 2 ^ fuel := by dsimp [mid]; omega
      have hright : hi - mid ≤ 2 ^ fuel := by dsimp [mid]; omega
      cases hm : ask mid
      · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih lo mid hmidlo hleft hlo hm
        simpa [search, hshort, ← show mid = lo + (hi - lo) / 2 from rfl, hm] using
          And.intro h₁ (And.intro (h₂.trans hmidhi) (And.intro h₃ (And.intro h₄
            (Nat.add_le_add_right h₅ 1))))
      · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih mid hi hmidhi hright hm hhi
        simpa [search, hshort, ← show mid = lo + (hi - lo) / 2 from rfl, hm] using
          And.intro (hmidlo.le.trans h₁) (And.intro h₂ (And.intro h₃ (And.intro h₄
            (Nat.add_le_add_right h₅ 1))))

/-- Correct length tests yield the exact optimum, including a witness at that
length through `CommonLength`, with at most `fuel` queries to the verifier. -/
theorem exact_common_length (A : Word α n) (B : Word α m) (ask : ℕ → Bool) (fuel : ℕ)
    (hask : ∀ d, ask d = true ↔ CommonLength A B d) (hf : min n m + 1 ≤ 2 ^ fuel) :
    let out := search ask fuel 0 (min n m + 1)
    CommonLength A B out.1 ∧ (∀ d, CommonLength A B d → d ≤ out.1) ∧ out.2 ≤ fuel := by
  let hi := min n m + 1
  have hzero : CommonLength A B 0 := ⟨0, 0, matchAt_zero A B 0 0⟩
  have htop : ask hi = false := by
    cases ha : ask hi
    · rfl
    · have hc := commonLength_le A B ((hask hi).mp ha)
      dsimp [hi] at hc
      omega
  obtain ⟨_, _, htrue, hfalse, hcost⟩ := search_spec ask fuel 0 hi (by dsimp [hi]; omega)
    (by simpa [hi] using hf) ((hask 0).mpr hzero) htop
  refine ⟨(hask _).mp htrue, ?_, hcost⟩
  intro d hd
  by_contra hgreater
  have hsmall := commonLength_mono A B (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgreater)) hd
  have hbad := (hask _).mpr hsmall
  rw [hfalse] at hbad
  contradiction

/-- The logarithmic-fuel entry point bounds the number of length tests. -/
theorem logarithmic_common_length (A : Word α n) (B : Word α m) (ask : ℕ → Bool)
    (hask : ∀ d, ask d = true ↔ CommonLength A B d) :
    let fuel := Nat.clog 2 (min n m + 1)
    let out := search ask fuel 0 (min n m + 1)
    CommonLength A B out.1 ∧ (∀ d, CommonLength A B d → d ≤ out.1) ∧ out.2 ≤ fuel :=
  exact_common_length A B ask _ hask (Nat.le_pow_clog (by decide) _)

/-- The crossover from Lemmas 3.1 and 3.2 bounds both time expressions by
`c² * sqrt c`, with `c³ = n`. This is the `n^(5/6)` term before length search. -/
theorem crossover_bound (c d : ℝ) (hc : 0 < c) :
    (if d ≤ c then c ^ 2 * Real.sqrt d else c ^ 3 / Real.sqrt d) ≤ c ^ 2 * Real.sqrt c := by
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (sq_nonneg c)
  · have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    calc
      _ ≤ c ^ 3 / Real.sqrt c := div_le_div_of_nonneg_left (pow_nonneg hc.le _) hs
        (Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge hd)))
      _ = _ := by
        apply (div_eq_iff (ne_of_gt hs)).mpr
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hc.le]
        ring

/-- The ordered list of verifier requests on a particular binary-search path. -/
def lengthTests (ask : ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then []
      else
        let mid := lo + (hi - lo) / 2
        mid :: if ask mid then lengthTests ask fuel mid hi else lengthTests ask fuel lo mid

/-- The transcript length equals the call counter of the search. -/
theorem lengthTests_length (ask : ℕ → Bool) (fuel lo hi : ℕ) :
    (lengthTests ask fuel lo hi).length = (search ask fuel lo hi).2 := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      by_cases hs : hi ≤ lo + 1
      · simp [lengthTests, search, hs]
      · cases hm : ask (lo + (hi - lo) / 2) <;> simp [lengthTests, search, hs, hm, ih]

/-- The call counter is bounded by fuel on every execution, including paths
with incorrect oracle answers. -/
theorem search_calls_le_fuel (ask : ℕ → Bool) (fuel lo hi : ℕ) :
    (search ask fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
      by_cases hs : hi ≤ lo + 1
      · simp [search, hs]
      · cases hm : ask (lo + (hi - lo) / 2) <;> simp [search, hs, hm, ih]

/-- Agreement at every test on the reference path forces the entire
adaptive execution, including the call count, to agree. -/
theorem search_eq_of_agrees_on_tests (ref ask : ℕ → Bool) (fuel lo hi : ℕ)
    (h : ∀ d ∈ lengthTests ref fuel lo hi, ask d = ref d) :
    search ask fuel lo hi = search ref fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      by_cases hs : hi ≤ lo + 1
      · simp [search, hs]
      · let mid := lo + (hi - lo) / 2
        have hmid : ask mid = ref mid := h mid (by simp [lengthTests, hs, mid])
        simp only [search, ite_eq_right hs, ← show mid = lo + (hi - lo) / 2 from rfl, hmid]
        cases hm : ref mid
        · simp only [Bool.false_eq_true, ite_false]
          rw [ih lo mid]
          intro d hd
          exact h d (by simp [lengthTests, hs, ← show mid = lo + (hi - lo) / 2 from rfl, hm, hd])
        · simp only [ite_true]
          rw [ih mid hi]
          intro d hd
          exact h d (by simp [lengthTests, hs, ← show mid = lo + (hi - lo) / 2 from rfl, hm, hd])

/-- Section 3.1.3 of [LeGallSeddighin22], for a uniformly sampled seed from
the supplied finite set. If each length on the reference transcript has at
most `errors` bad seeds, at most `fuel * errors` seeds can return a wrong
answer. Every run uses at most `fuel` verifier calls. No independence
assumption is needed for this union bound. -/
theorem randomized_common_length {Seed : Type*} (A : Word α n) (B : Word α m)
    (seeds : Finset Seed) (ask : Seed → ℕ → Bool) (ref : ℕ → Bool) (errors : ℕ)
    (hRef : ∀ d, ref d = true ↔ CommonLength A B d)
    (hErrors : ∀ d, (seeds.filter fun s => ask s d ≠ ref d).card ≤ errors) :
    let fuel := Nat.clog 2 (min n m + 1)
    let out := fun s => search (ask s) fuel 0 (min n m + 1)
    (∀ s, (out s).2 ≤ fuel) ∧
      (seeds.filter fun s => (out s).1 ≠ (search ref fuel 0 (min n m + 1)).1).card ≤
        fuel * errors ∧
      CommonLength A B (search ref fuel 0 (min n m + 1)).1 ∧
      (∀ d, CommonLength A B d → d ≤ (search ref fuel 0 (min n m + 1)).1) := by
  classical
  dsimp only
  let fuel := Nat.clog 2 (min n m + 1)
  let hi := min n m + 1
  let tests := lengthTests ref fuel 0 hi
  have hUnion (ds : List ℕ) :
      (seeds.filter fun s => ∃ d ∈ ds, ask s d ≠ ref d).card ≤ ds.length * errors := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
        have he : (seeds.filter fun s => ∃ e ∈ d :: ds, ask s e ≠ ref e) =
            (seeds.filter fun s => ask s d ≠ ref d) ∪
              (seeds.filter fun s => ∃ e ∈ ds, ask s e ≠ ref e) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons]
          constructor
          · rintro ⟨hs, e, rfl | he, hb⟩
            · exact Or.inl ⟨hs, hb⟩
            · exact Or.inr ⟨hs, e, he, hb⟩
          · rintro (⟨hs, hb⟩ | ⟨hs, e, he, hb⟩)
            · exact ⟨hs, d, Or.inl rfl, hb⟩
            · exact ⟨hs, e, Or.inr he, hb⟩
        rw [he, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm (ds.length * errors) errors]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hErrors d) ih)
  obtain ⟨hFound, hMax, hCalls⟩ := logarithmic_common_length A B ref hRef
  refine ⟨fun s => search_calls_le_fuel _ _ _ _, ?_, hFound, hMax⟩
  calc
    _ ≤ (seeds.filter fun s => ∃ d ∈ tests, ask s d ≠ ref d).card := by
      apply Finset.card_le_card
      intro s hs
      obtain ⟨hs, hwrong⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      by_contra hn
      apply hwrong
      apply congrArg Prod.fst
      exact search_eq_of_agrees_on_tests ref (ask s) fuel 0 hi
        (fun d hd => by by_contra hbad; exact hn ⟨d, hd, hbad⟩)
    _ ≤ tests.length * errors := hUnion tests
    _ ≤ fuel * errors := by
      rw [show tests.length = (search ref fuel 0 hi).2 from lengthTests_length _ _ _ _]
      exact Nat.mul_le_mul_right _ hCalls

end Qatlib.Papers.FineString22.LengthSearch
