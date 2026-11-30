/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The dyadic influence alternatives in junta testing

[Ambainis, Belovs, Regev and de Wolf, arXiv:1507.03126v1,
Lemma 4.3](https://arxiv.org/html/1507.03126v1#S4).
Influences are listed in decreasing order, from index zero, with zeros
after the last variable. A large sum from index `k` through `200k-1`
forces the paper's first-kind threshold for a dyadic number of extra
variables. The proof uses a finite condensation bound for the ordered list.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace Qatlib.Papers.GrpJuntaTest15.MainResults

/-- The singleton-influence threshold for the first-kind case indexed by `ℓ`. -/
noncomputable def influenceThreshold (ε : ℝ) (k ℓ : ℕ) : ℝ :=
  ε / ((2 : ℝ) ^ (ℓ + 3) * Real.logb 2 (400 * (k : ℝ)))

/-- The list of ordered variable influences extended by zero beyond its length. -/
def paddedInfluence {n : ℕ} (a : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then a ⟨j, hj⟩ else 0

private theorem log_cutoff_le (k : ℕ) (hk : 0 < k) :
    ((Nat.log 2 (200 * k) : ℕ) : ℝ) + 1 ≤ Real.logb 2 (400 * (k : ℝ)) := by
  let L := Nat.log 2 (200 * k)
  have hp : (2 : ℕ) ^ L ≤ 200 * k :=
    Nat.pow_log_le_self 2 (by positivity)
  have hp' : (2 : ℝ) ^ L ≤ 200 * (k : ℝ) := by exact_mod_cast hp
  have hle : (2 : ℝ) ^ (L + 1) ≤ 400 * (k : ℝ) := by
    rw [pow_succ]
    linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
  simpa [L, Real.logb_pow] using hlog

/-- A large tail of sorted influences forces the threshold at one dyadic
endpoint. Every earlier entry is then also above the threshold. -/
theorem exists_dyadic_influence_prefix (a : ℕ → ℝ) (ha : Antitone a)
    (hnonneg : ∀ j, 0 ≤ a j) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hmass : ε / 2 ≤ ∑ j ∈ Ico k (200 * k), a j) :
    ∃ ℓ ≤ Nat.log 2 (200 * k), ∀ j < k + 2 ^ ℓ, influenceThreshold ε k ℓ ≤ a j := by
  let L := Nat.log 2 (200 * k)
  let B := Real.logb 2 (400 * (k : ℝ))
  let u : ℕ → ℕ := fun m => k - 1 + 2 ^ m
  have hLB : (L : ℝ) + 1 ≤ B := log_cutoff_le k hk
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hLB
  have hu0 : u 0 = k := by
    simp only [u, pow_zero]
    omega
  have hcut : 200 * k ≤ u (L + 1) := by
    have hp : 200 * k < (2 : ℕ) ^ (L + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (200 * k)
    simp only [u]
    omega
  have hinc (m : ℕ) : u (m + 1) - u m = 2 ^ m := by
    simp only [u, pow_succ, Nat.mul_two, ← Nat.add_assoc, Nat.add_sub_cancel_left]
  have hu : Monotone u := fun _ _ h =>
    Nat.add_le_add_left (pow_right_mono₀ (by decide : (1 : ℕ) ≤ 2) h) _
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → a n ≤ a m := fun _ _ _ h => ha h
  have hcond := le_sum_schlomilch' hmono
    (u := u) (fun m => by dsimp [u]; positivity) hu (L + 1)
  rw [hu0] at hcond
  have hsum : (∑ j ∈ Ico k (200 * k), a j) ≤ ∑ j ∈ Ico k (u (L + 1)), a j :=
    sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Ico.mpr ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2.trans_le hcut⟩)
      (fun j _ _ => hnonneg j)
  suffices hprefix : ∃ ℓ ≤ L, influenceThreshold ε k ℓ ≤ a (u ℓ) by
    obtain ⟨ℓ, hℓ, hp⟩ := hprefix
    refine ⟨ℓ, hℓ, fun j hj => hp.trans (ha ?_)⟩
    dsimp [u]
    omega
  by_contra hmissing
  have hterm (m : ℕ) (hm : m ∈ range (L + 1)) :
      (u (m + 1) - u m) • a (u m) ≤ ε / (8 * B) := by
    have hm' : m ≤ L := Nat.le_of_lt_succ (mem_range.mp hm)
    have hpoint : a (u m) < influenceThreshold ε k m :=
      lt_of_not_ge (fun h => hmissing ⟨m, hm', h⟩)
    rw [hinc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2 : ℝ) ^ m * a (u m) ≤ (2 : ℝ) ^ m * influenceThreshold ε k m :=
        mul_le_mul_of_nonneg_left hpoint.le (by positivity)
      _ = ε / (8 * B) := by
        change (2 : ℝ) ^ m * (ε / ((2 : ℝ) ^ (m + 3) * B)) = _
        rw [pow_add]
        norm_num
        field_simp
  have hfinal : (∑ m ∈ range (L + 1), (u (m + 1) - u m) • a (u m)) ≤ ε / 8 := by
    calc
      _ ≤ ∑ _m ∈ range (L + 1), ε / (8 * B) := sum_le_sum hterm
      _ = ((L : ℝ) + 1) * (ε / (8 * B)) := by
        simp [nsmul_eq_mul]
      _ ≤ B * (ε / (8 * B)) :=
        mul_le_mul_of_nonneg_right hLB (by positivity)
      _ = ε / 8 := by field_simp
  have hsmall := hsum.trans (hcond.trans hfinal)
  linarith

/-- The finite form of Lemma 4.3. The second-kind inequality holds, or
at least `k + 2^ℓ` variables meet the paper's first-kind threshold. -/
theorem lemma4_3_influence_alternatives {n : ℕ} (a : Fin n → ℝ) (ha : Antitone a)
    (hnonneg : ∀ i, 0 ≤ a i) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (∑ j ∈ Ico k (200 * k), paddedInfluence a j) ≤ ε / 2 ∨
      ∃ ℓ ≤ Nat.log 2 (200 * k),
        k + 2 ^ ℓ ≤ (univ.filter (fun i => influenceThreshold ε k ℓ ≤ a i)).card := by
  classical
  by_cases hsmall : (∑ j ∈ Ico k (200 * k), paddedInfluence a j) ≤ ε / 2
  · exact Or.inl hsmall
  have hpnonneg (j : ℕ) : 0 ≤ paddedInfluence a j := by
    unfold paddedInfluence
    split_ifs
    · exact hnonneg _
    · exact le_rfl
  have hpanti : Antitone (paddedInfluence a) := by
    intro i j hij
    by_cases hj : j < n
    · have hi : i < n := hij.trans_lt hj
      simpa [paddedInfluence, hi, hj] using ha (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    · simpa [paddedInfluence, hj] using hpnonneg i
  obtain ⟨ℓ, hℓ, hp⟩ :=
    exists_dyadic_influence_prefix _ hpanti hpnonneg hk hε (le_of_lt (lt_of_not_ge hsmall))
  have hlog := log_cutoff_le k hk
  have hth : 0 < influenceThreshold ε k ℓ := by
    have hB : 0 < Real.logb 2 (400 * (k : ℝ)) := lt_of_lt_of_le (by positivity) hlog
    unfold influenceThreshold
    positivity
  have hn : k + 2 ^ ℓ ≤ n := by
    by_contra hlt
    have h := hp n (Nat.lt_of_not_ge hlt)
    simp [paddedInfluence] at h
    exact hth.not_ge h
  let embed := Fin.castLEEmb hn
  have hsubset : (univ.map embed) ⊆ univ.filter (fun i => influenceThreshold ε k ℓ ≤ a i) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    have hjn : j.val < n := j.isLt.trans_le hn
    simp only [mem_filter, mem_univ, true_and]
    change influenceThreshold ε k ℓ ≤ a ⟨j.val, hjn⟩
    simpa only [paddedInfluence, dite_eq_left hjn] using hp j.val j.isLt
  exact Or.inr ⟨ℓ, hℓ, by simpa using card_le_card hsubset⟩

end Qatlib.Papers.GrpJuntaTest15.MainResults
