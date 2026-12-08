/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSimon97.MainResults.AdaptiveTranscript

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision and decision probabilities of adaptive Simon machines

[BrassardHoyer1997], Theorem 9, [arXiv](https://arxiv.org/abs/quant-ph/9704027v1).
Count the clean leaves of the actual execution over a finite uniform coin tape
and all exact Simon oracles. A leaf excludes the address differences of that
leaf alone. The common factorial completion count lets one sum the bounds
without treating the query set of a randomized adaptive execution as fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ExactSimon97.MainResults.Adaptive

open Qatlib.Papers.ExactSimon97.MainResults
open scoped BigOperators

/-- A collision-free run returns distinct labels for its distinct queried addresses. -/
def Machine.NoCollision {Coin : Type*} {n k : ℕ} (M : Machine Coin n k)
    (o : Experiment Coin n) : Prop := Function.Injective (M.replies o)

/-- The actual output of the random-tape execution agrees with the target bit. -/
def Machine.Correct {Coin : Type*} {n k : ℕ} (M : Machine Coin n k) (γ : BoolVec n → Bool)
    (o : Experiment Coin n) : Prop := M.output o.1 (M.replies o) = γ o.2.1.val

/-- Each decision bit occurs on exactly half of the binary words at this length. -/
def Balanced {n : ℕ} (γ : BoolVec n → Bool) : Prop :=
  ∀ b, Nat.card {s : BoolVec n // γ s = b} = 2 ^ (n - 1)

/-- The success probability conditioned on a collision-free path. -/
noncomputable def successGivenNoCollision {Coin : Type*} {n k : ℕ} (M : Machine Coin n k)
    (γ : BoolVec n → Bool) : ℝ :=
  (Nat.card {o : Experiment Coin n // M.NoCollision o ∧ M.Correct γ o} : ℝ) /
    Nat.card {o : Experiment Coin n // M.NoCollision o}

private theorem alphabet_twice (n : ℕ) (hn : 0 < n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  cases n with
  | zero => omega
  | succ n => simp [pow_succ']

private theorem card_complement {n : ℕ} (F : Finset (BoolVec n)) :
    Nat.card {s : BoolVec n // s ∉ F} = 2 ^ n - F.card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    ← Nat.card_eq_fintype_card, word_card]

private theorem sum_completion_scale (Coin : Type*) [Fintype Coin] (n k a : ℕ)
    (hk : k ≤ 2 ^ (n - 1)) :
    (∑ _p : Coin × (Fin k ↪ Answer n), a * (2 ^ (n - 1) - k).factorial) =
      (Nat.card Coin * (2 ^ (n - 1)).factorial) * a := by
  classical
  have hcard : Fintype.card (Coin × (Fin k ↪ Answer n)) =
      Nat.card Coin * (2 ^ (n - 1)).descFactorial k := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := Coin), ← Nat.card_eq_fintype_card (α := Answer n), word_card]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hcard]
  calc
    _ = (Nat.card Coin * ((2 ^ (n - 1) - k).factorial * (2 ^ (n - 1)).descFactorial k)) * a := by
      ac_rfl
    _ = _ := by rw [Nat.factorial_mul_descFactorial hk]

private theorem noCollision_count_lb {Coin : Type*} [Fintype Coin] {n k : ℕ}
    (M : Machine Coin n k) (hk : 0 < k) (hM : M.DistinctQueries)
    (hbudget : k ≤ 2 ^ (n - 1)) :
    (Nat.card Coin * (2 ^ (n - 1)).factorial) * (2 ^ n - k * k) ≤
      Nat.card {o : Experiment Coin n // M.NoCollision o} := by
  classical
  have h := clean_experiment_card M hk hM (fun _ _ _ => True)
  simp only [and_true] at h
  change Nat.card {o : Experiment Coin n // M.NoCollision o} = _ at h
  rw [h, ← sum_completion_scale Coin n k _ hbudget]
  refine Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ ?_
  rw [card_complement]
  exact Nat.sub_le_sub_left (forbidden_card_le _) _

private theorem clean_correct_count_ub {Coin : Type*} [Fintype Coin] {n k : ℕ}
    (M : Machine Coin n k) (hk : 0 < k) (hM : M.DistinctQueries)
    (hbudget : k ≤ 2 ^ (n - 1)) (γ : BoolVec n → Bool) (hγ : Balanced γ) :
    Nat.card {o : Experiment Coin n // M.NoCollision o ∧ M.Correct γ o} ≤
      (Nat.card Coin * (2 ^ (n - 1)).factorial) * 2 ^ (n - 1) := by
  classical
  change Nat.card {o : Experiment Coin n // Function.Injective (M.replies o) ∧
    M.output o.1 (M.replies o) = γ o.2.1.val} ≤ _
  rw [clean_experiment_card M hk hM (fun c y s => M.output c y = γ s),
    ← sum_completion_scale Coin n k _ hbudget]
  refine Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ ?_
  rw [← hγ (M.output p.1 p.2)]
  exact Finite.card_le_of_embedding
    ⟨fun s => ⟨s.val, s.property.2.symm⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun z : {s : BoolVec n // γ s = M.output p.1 p.2} => z.val) h)⟩

private theorem source_thresholds (n k : ℕ) (hn : 4 ≤ n) (hqueries : k ^ 3 ≤ 2 ^ n) :
    k ≤ 2 ^ (n - 1) ∧ k * k < 2 ^ n ∧
      ((2 ^ (n - 1) : ℕ) : ℝ) / ((2 ^ n - k * k : ℕ) : ℝ) <
        1 / 2 + ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ := by
  let t := (2 : ℝ) ^ ((n : ℝ) / 3)
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht3 : t ^ 3 = (2 : ℝ) ^ n := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast (by norm_num : (2 : ℝ) ≥ 0),
      show (n : ℝ) / 3 * (3 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h
    exact h
  have ht2 : 2 < t := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht.le (by norm_num : 3 ≠ 0)).1
    rw [ht3]
    norm_num
    linarith
  have hk3 : (k : ℝ) ^ 3 ≤ t ^ 3 := by
    rw [ht3]
    exact_mod_cast hqueries
  have hkt : (k : ℝ) ≤ t :=
    (pow_le_pow_iff_left₀ (by positivity) ht.le (by norm_num : 3 ≠ 0)).1 hk3
  have hkt2 : (k : ℝ) * k ≤ t ^ 2 := by
    rw [← pow_two]
    gcongr
  have htGap : 0 < t ^ 3 - t ^ 2 := by
    rw [show t ^ 3 - t ^ 2 = t ^ 2 * (t - 1) by ring]
    exact mul_pos (pow_pos ht 2) (by linarith)
  have hsize : k * k < 2 ^ n := by
    have h : (k : ℝ) * k < (2 : ℝ) ^ n := by rw [← ht3]; linarith
    exact_mod_cast h
  have htwice := alphabet_twice n (by omega)
  have halphabet : k ≤ 2 ^ (n - 1) := by
    by_cases hk : 2 ≤ k
    · have h : k * 2 ≤ k * k := Nat.mul_le_mul_left _ hk
      omega
    · have h : 0 < (2 : ℕ) ^ (n - 1) := by positivity
      omega
  have hhalf : ((2 ^ (n - 1) : ℕ) : ℝ) = t ^ 3 / 2 := by
    have h : 2 * ((2 ^ (n - 1) : ℕ) : ℝ) = t ^ 3 := by rw [ht3]; exact_mod_cast htwice
    linarith
  refine ⟨halphabet, hsize, ?_⟩
  rw [hhalf, Nat.cast_sub hsize.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← ht3]
  calc
    _ ≤ (t ^ 3 / 2) / (t ^ 3 - t ^ 2) :=
      div_le_div₀ (by positivity) le_rfl htGap (by linarith)
    _ = 1 / 2 + (2 * (t - 1))⁻¹ := by
      have ht1 : 0 < t - 1 := by linarith
      rw [show t ^ 3 - t ^ 2 = t ^ 2 * (t - 1) by ring]
      field_simp [ht.ne', ht1.ne']
      ring
    _ < 1 / 2 + t⁻¹ := by
      have hi := (inv_lt_inv₀ (by linarith : 0 < 2 * (t - 1)) ht).2 (by linarith)
      linarith

/-- For a positive query budget in Theorem 9, the actual collision event
has probability below `2^(-n/3)`. Conditioned on clean execution, the
decision success probability is below `1/2 + 2^(-n/3)`. The tape and the
exact oracle are sampled independently and uniformly. -/
theorem adaptive_theorem9 {Coin : Type*} [Fintype Coin] [Nonempty Coin] {n k : ℕ}
    (M : Machine Coin n k) (hM : M.DistinctQueries) (γ : BoolVec n → Bool)
    (hγ : Balanced γ) (hn : 4 ≤ n) (hk : 0 < k) (hqueries : k ^ 3 ≤ 2 ^ n) :
    probability (fun o : Experiment Coin n => ¬ M.NoCollision o) <
      ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ ∧
    successGivenNoCollision M γ < 1 / 2 + ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ := by
  classical
  obtain ⟨ha, hsize, hconditional⟩ := source_thresholds n k hn hqueries
  let Ω := Experiment Coin n
  let scale := Nat.card Coin * (2 ^ (n - 1)).factorial
  let clean := Nat.card {o : Ω // M.NoCollision o}
  let bad := Nat.card {o : Ω // ¬ M.NoCollision o}
  let wins := Nat.card {o : Ω // M.NoCollision o ∧ M.Correct γ o}
  have hp : 0 < scale := Nat.mul_pos (Nat.card_pos) (Nat.factorial_pos _)
  have hall : Nat.card Ω = scale * (2 ^ n - 1) := by
    rw [experiment_card]
    dsimp [scale]
    ac_rfl
  have hclean : scale * (2 ^ n - k * k) ≤ clean := noCollision_count_lb M hk hM ha
  have hwins : wins ≤ scale * 2 ^ (n - 1) := clean_correct_count_ub M hk hM ha γ hγ
  have hsplit : bad = Nat.card Ω - clean := by
    let _ : Fintype Ω := Fintype.ofFinite Ω
    simp only [bad, clean, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hk1 : 1 ≤ k * k := Nat.mul_pos hk hk
  have hbad : bad ≤ scale * (k * k - 1) := by
    rw [hsplit, hall]
    calc
      _ ≤ scale * (2 ^ n - 1) - scale * (2 ^ n - k * k) := Nat.sub_le_sub_left hclean _
      _ = _ := by rw [← Nat.mul_sub, show 2 ^ n - 1 - (2 ^ n - k * k) = k * k - 1 by omega]
  have hpR : (scale : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hp)
  have hpPos : 0 < (scale : ℝ) := by exact_mod_cast hp
  have hden : 0 < ((2 ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 ^ n - 1 by omega)
  have hdenClean : 0 < ((2 ^ n - k * k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hsize
  constructor
  · change (bad : ℝ) / Nat.card Ω < _
    rw [hall, Nat.cast_mul]
    calc
      _ ≤ ((scale : ℝ) * ((k * k - 1 : ℕ) : ℝ)) / ((scale : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hbad) (mul_nonneg hpPos.le hden.le)
      _ = ((k * k - 1 : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) := mul_div_mul_left _ _ hpR
      _ < _ := by
        rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ n), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact theorem9_event_probability_bound n k (k * k - 1) (by omega) hqueries (by omega)
  · change (wins : ℝ) / clean < _
    calc
      _ ≤ ((scale : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ)) /
          ((scale : ℝ) * ((2 ^ n - k * k : ℕ) : ℝ)) :=
        div_le_div₀ (by positivity) (by exact_mod_cast hwins) (mul_pos hpPos hdenClean)
          (by exact_mod_cast hclean)
      _ = _ := mul_div_mul_left _ _ hpR
      _ < _ := hconditional

/-- A zero-query machine ignores the result of a single dummy query, so the
same collision and conditional bounds apply to its original run. -/
theorem adaptive_theorem9_zero {Coin : Type*} [Fintype Coin] [Nonempty Coin] {n : ℕ}
    (M : Machine Coin n 0) (γ : BoolVec n → Bool) (hγ : Balanced γ) (hn : 4 ≤ n) :
    probability (fun o : Experiment Coin n => ¬ M.NoCollision o) <
      ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ ∧
    successGivenNoCollision M γ < 1 / 2 + ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ := by
  let padded : Machine Coin n 1 := ⟨M.tree, fun c _ => M.output c Fin.elim0⟩
  have hdistinct : padded.DistinctQueries := fun _ _ _ _ _ => Subsingleton.elim _ _
  have hcoll : padded.NoCollision = M.NoCollision := by
    funext o
    exact propext ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  have hcorrect : padded.Correct γ = M.Correct γ := by
    funext o
    change (M.output o.1 Fin.elim0 = γ o.2.1.val) =
      (M.output o.1 (M.replies o) = γ o.2.1.val)
    rw [show M.replies o = Fin.elim0 from Subsingleton.elim _ _]
  have h := adaptive_theorem9 padded hdistinct γ hγ hn (by decide) (by
    rw [one_pow]
    exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n))
  unfold successGivenNoCollision at h ⊢
  rwa [hcoll, hcorrect] at h

/-- The unconditional success bound combines the two actual probabilities
rather than using a collision probability for a fixed, nonadaptive query set. -/
theorem adaptive_theorem9_total {Coin : Type*} [Fintype Coin] [Nonempty Coin] {n k : ℕ}
    (M : Machine Coin n k) (hM : M.DistinctQueries) (γ : BoolVec n → Bool)
    (hγ : Balanced γ) (hn : 4 ≤ n) (hk : 0 < k) (hqueries : k ^ 3 ≤ 2 ^ n) :
    probability (M.Correct γ) < 1 / 2 + 2 * ((2 : ℝ) ^ ((n : ℝ) / 3))⁻¹ := by
  classical
  obtain ⟨ha, hsize, _⟩ := source_thresholds n k hn hqueries
  have hclean := noCollision_count_lb M hk hM ha
  let Ω := Experiment Coin n
  let win := {o : Ω // M.Correct γ o}
  let wc := {w : win // M.NoCollision w.val}
  let wb := {w : win // ¬ M.NoCollision w.val}
  let clean := {o : Ω // M.NoCollision o}
  let cw := {o : Ω // M.NoCollision o ∧ M.Correct γ o}
  let bad := {o : Ω // ¬ M.NoCollision o}
  have hsplit : Nat.card win = Nat.card wc + Nat.card wb := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun w : win => M.NoCollision w.val)).symm
  have he : Nat.card wc = Nat.card cw := Nat.card_congr
    (show wc ≃ cw from
      ⟨fun z => ⟨z.val.val, z.property, z.val.property⟩,
        fun z => ⟨⟨z.val, z.property.2⟩, z.property.1⟩, fun _ => rfl, fun _ => rfl⟩)
  have hb : Nat.card wb ≤ Nat.card bad := Finite.card_le_of_embedding
    ⟨fun z => ⟨z.val.val, z.property⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : bad => z.val) h))⟩
  have hall : Nat.card clean ≤ Nat.card Ω := Finite.card_le_of_embedding
    ⟨Subtype.val, Subtype.val_injective⟩
  have hc : 0 < (Nat.card clean : ℝ) := by
    exact_mod_cast lt_of_lt_of_le
      (Nat.mul_pos (Nat.mul_pos Nat.card_pos (Nat.factorial_pos _)) (Nat.sub_pos_of_lt hsize)) hclean
  have h : probability (M.Correct γ) ≤
      successGivenNoCollision M γ + probability (fun o : Ω => ¬ M.NoCollision o) := by
    change (Nat.card win : ℝ) / Nat.card Ω ≤
      (Nat.card cw : ℝ) / Nat.card clean + (Nat.card bad : ℝ) / Nat.card Ω
    rw [hsplit, he, Nat.cast_add, add_div]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) hc (by exact_mod_cast hall))
      (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity))
  obtain ⟨hb', hc'⟩ := adaptive_theorem9 M hM γ hγ hn hk hqueries
  linarith

end Qatlib.Papers.ExactSimon97.MainResults.Adaptive
