/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Initial mismatch and parallel-round weight budgets

[LeverrierZemor2022TannerDecoding], Sections 5 and 6 and the proof of
Theorem 2, in [arXiv:2206.07571v2](https://arxiv.org/abs/2206.07571v2).
Each of the two vertex classes partitions the qubits into disjoint local
views. Minimum-weight local representatives of the observed syndromes
give an initial mismatch of weight at most four times the error weight.
A separate potential estimate controls the sum of the weights seen when
halving rounds are interspersed with bounded increases.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.QCodeDecoding22

/-- Restrict the error to qubits with owner `v` and extend by zero. -/
def localWord {Q V : Type*} [DecidableEq V] (owner : Q → V)
    (e : Q → ZMod 2) (v : V) : Q → ZMod 2 :=
  fun q => if owner q = v then e q else 0

/-- The weight of a sum is at most the sum of the two binary weights. -/
private theorem weight_add_le {Q : Type*} [Fintype Q] (x y : Q → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h := hammingDist_triangle x (0 : Q → ZMod 2) y
  rwa [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm,
    show -x = x from funext fun q => ZModModule.neg_eq_self (x q)] at h

/-- A finite sum of local binary words has at most their total weight. -/
private theorem weight_sum_le {Q I : Type*} [Fintype Q] (s : Finset I) (x : I → Q → ZMod 2) :
    hammingNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hammingNorm (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weight_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- In one vertex class each qubit has exactly one owner, so the weights of
the zero-extended local error words add up to the global weight. -/
theorem sum_local_word_weights {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V]
    (owner : Q → V) (e : Q → ZMod 2) :
    (∑ v, hammingNorm (localWord owner e v)) = hammingNorm e := by
  have hcount (x : Q → ZMod 2) : hammingNorm x = ∑ q, if x q ≠ 0 then 1 else 0 :=
    (Finset.sum_boole (fun q => x q ≠ 0) Finset.univ).symm
  simp only [hcount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : e q = 0
  · simp [localWord, h]
  · have H (v : V) : localWord owner e v q ≠ 0 ↔ v = owner q := by
      by_cases hv : v = owner q
      · subst v
        simp [localWord, h]
      · simp [localWord, Ne.symm hv, hv]
    simp [H, h]

/-- The minimum-weight representatives of the two families of local
syndromes exist. The mismatch, obtained by summing their differences from
the actual local errors over both families, has weight at most `4 |e|`. -/
theorem exists_local_representatives_mismatch_le {Q V S : Type*}
    [Fintype Q] [Fintype V] [DecidableEq V]
    (owner : Fin 2 → Q → V) (check : Fin 2 → V → (Q → ZMod 2) → S) (e : Q → ZMod 2) :
    ∃ ε : Fin 2 → V → Q → ZMod 2,
      (∀ a v q, owner a q ≠ v → ε a v q = 0) ∧
      (∀ a v, check a v (ε a v) = check a v (localWord (owner a) e v)) ∧
      (∀ a v x, (∀ q, owner a q ≠ v → x q = 0) →
        check a v x = check a v (localWord (owner a) e v) →
        hammingNorm (ε a v) ≤ hammingNorm x) ∧
      hammingNorm (∑ a, ∑ v, (localWord (owner a) e v + ε a v)) ≤ 4 * hammingNorm e := by
  classical
  have hlocal (a : Fin 2) (v : V) (q : Q) (hq : owner a q ≠ v) :
      localWord (owner a) e v q = 0 := by simp [localWord, hq]
  have hmin (a : Fin 2) (v : V) :
      ∃ x : Q → ZMod 2, (∀ q, owner a q ≠ v → x q = 0) ∧
        check a v x = check a v (localWord (owner a) e v) ∧
        ∀ y, (∀ q, owner a q ≠ v → y q = 0) →
          check a v y = check a v (localWord (owner a) e v) →
          hammingNorm x ≤ hammingNorm y := by
    let candidates := Finset.univ.filter fun x : Q → ZMod 2 =>
      (∀ q, owner a q ≠ v → x q = 0) ∧
        check a v x = check a v (localWord (owner a) e v)
    have he : localWord (owner a) e v ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlocal a v, rfl⟩
    obtain ⟨x, hx, hmin⟩ := candidates.exists_min_image hammingNorm ⟨_, he⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and] at hx hmin
    exact ⟨x, hx.1, hx.2, fun y hy hs => hmin y ⟨hy, hs⟩⟩
  choose ε hs hc hm using hmin
  refine ⟨ε, hs, hc, hm, ?_⟩
  have hside (a : Fin 2) :
      hammingNorm (∑ v, (localWord (owner a) e v + ε a v)) ≤ 2 * hammingNorm e := by
    calc
      _ ≤ ∑ v, hammingNorm (localWord (owner a) e v + ε a v) := weight_sum_le _ _
      _ ≤ ∑ v, 2 * hammingNorm (localWord (owner a) e v) := by
        apply Finset.sum_le_sum
        intro v _
        have h := hm a v (localWord (owner a) e v) (hlocal a v) rfl
        have h' := weight_add_le (localWord (owner a) e v) (ε a v)
        omega
      _ = _ := by rw [← Finset.mul_sum, sum_local_word_weights]
  calc
    _ ≤ ∑ a, hammingNorm (∑ v, (localWord (owner a) e v + ε a v)) := weight_sum_le _ _
    _ ≤ ∑ _a : Fin 2, 2 * hammingNorm e := Finset.sum_le_sum fun a _ => hside a
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      omega

/-- When parallel rounds halve the current decomposition weight, the sum of
their starting weights is bounded by twice the initial weight plus twice
the total allowed weight increase in the intervening sequential rounds. -/
theorem sum_parallel_weights_le (potential increment : ℕ → ℕ) (parallel : ℕ → Bool)
    (hseq : ∀ k, parallel k = false → potential (k + 1) ≤ potential k + increment k)
    (hpar : ∀ k, parallel k = true → 2 * potential (k + 1) ≤ potential k) (n : ℕ) :
    (∑ k ∈ Finset.range n, if parallel k then potential k else 0) +
      2 * potential n ≤
    2 * potential 0 + 2 * ∑ k ∈ Finset.range n, if parallel k then 0 else increment k := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    cases hp : parallel n
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have h := hseq n hp
      omega
    · simp only [↓reduceIte, add_zero]
      have h := hpar n hp
      omega

end Qatlib.Papers.QCodeDecoding22
