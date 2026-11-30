/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A one-sided Hadamard-code property tester

[BuhrmanFortnowNewmanRoehrig2002], Definition 2.1 and Lemma 3.3,
use strict Hamming farness, repeated linearity checks, and a
Bernstein–Vazirani output test. We verify how the two stages give
one-sided acceptance, the far-input bound, and the query cap from the
single-trial rejection and decoder laws.

[Paper](https://arxiv.org/pdf/quant-ph/0201117v1)
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.QuantumProp02

/-- The Boolean oracle permutes basis labels by XOR on the target bit. -/
def bitOracle {S : Type*} (f : S → Bool) (input : S × Bool) : S × Bool :=
  (input.1, input.2 ^^ f input.1)

/-- Two queries undo each other on the computational basis. -/
theorem bit_oracle_involutive {S : Type*} (f : S → Bool) :
    Function.Involutive (bitOracle f) := by
  rintro ⟨i, b⟩
  cases b <;> cases h : f i <;> simp [bitOracle, h]

/-- The Hamming distance as a count of disagreement positions. -/
def hammingCount {S : Type*} [Fintype S] (f g : S → Bool) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ g x).card

/-- Strict farness from every function in the property, as in Definition 2.1. -/
def Far {S : Type*} [Fintype S] (P : Set (S → Bool)) (ε : ℝ) (f : S → Bool) : Prop :=
  ∀ g ∈ P, ε * Fintype.card S < (hammingCount f g : ℝ)

/-- Fraction of disagreement positions. -/
noncomputable def relativeDistance {S : Type*} [Fintype S] (f g : S → Bool) : ℝ :=
  (hammingCount f g : ℝ) / Fintype.card S

/-- A message and a query index of the same binary length. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Hadamard encoding, using the parity of the Boolean dot product. -/
def hadamard {n : ℕ} (message index : Word n) : Bool :=
  decide (((∑ i : Fin n, if message i && index i then (1 : ℕ) else 0) % 2) = 1)

/-- The property formed by the Hadamard codewords of the specified messages. -/
def codeProperty {n : ℕ} (messages : Finset (Word n)) : Set (Word n → Bool) :=
  {f | ∃ a ∈ messages, f = hadamard a}

/-- The acceptance probability with a fresh decoder following the linearity checks. -/
noncomputable def acceptProb {n : ℕ} (messages : Finset (Word n)) (pass : ℝ)
    (decoder : Word n → ℝ) : ℝ :=
  pass * ∑ a ∈ messages, decoder a

/-- Each linearity check costs three queries, followed by one query to decode. -/
def queryCount (linearityChecks : ℕ) : ℕ := 3 * linearityChecks + 1

/-- The two-stage procedure accepts exact members and rejects far inputs with probability
at least two thirds. We use a closeness cutoff at most one twelfth for the decoding step.
The linearity-check and fresh decoder probability laws are explicit inputs. -/
theorem hadamard_tester_correct {n : ℕ} (messages : Finset (Word n)) (f : Word n → Bool)
    (ε pass : ℝ) (decoder : Word n → ℝ)
    (hpass : pass ∈ Set.Icc (0 : ℝ) 1)
    (hMass : ∀ a, 0 ≤ decoder a) (hnorm : ∑ a, decoder a = 1)
    (hcomplete : ∀ a, f = hadamard a → pass = 1)
    (hlinear : (∀ a, min ε (1 / 12) < relativeDistance f (hadamard a)) → pass ≤ 1 / 3)
    (hBV : ∀ a, decoder a = (1 - 2 * relativeDistance f (hadamard a)) ^ 2) :
    (f ∈ codeProperty messages → acceptProb messages pass decoder = 1) ∧
      (Far (codeProperty messages) ε f → acceptProb messages pass decoder ≤ 1 / 3) := by
  classical
  have hsum0 : 0 ≤ ∑ a ∈ messages, decoder a := Finset.sum_nonneg fun a _ => hMass a
  have hsum1 : (∑ a ∈ messages, decoder a) ≤ 1 := by
    rw [← hnorm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hMass a
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haone : decoder a = 1 := by
      rw [hBV a]
      simp [relativeDistance, hammingCount]
    have hlo : decoder a ≤ ∑ b ∈ messages, decoder b :=
      Finset.single_le_sum (fun b _ => hMass b) ha
    rw [haone] at hlo
    have hmone : (∑ b ∈ messages, decoder b) = 1 := le_antisymm hsum1 hlo
    rw [acceptProb, hcomplete a rfl, hmone, one_mul]
  · intro hfar
    unfold acceptProb
    by_cases hall : ∀ a, min ε (1 / 12) < relativeDistance f (hadamard a)
    · calc
        _ ≤ (1 / 3 : ℝ) * (∑ a ∈ messages, decoder a) :=
          mul_le_mul_of_nonneg_right (hlinear hall) hsum0
        _ ≤ (1 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum1 (by norm_num)
        _ = _ := mul_one _
    · obtain ⟨a, ha⟩ := not_forall.mp hall
      have hnear := le_of_not_gt ha
      have hcard : (0 : ℝ) < Fintype.card (Word n) := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Word n))
      have hnot : a ∉ messages := by
        intro ha
        have hdist : ε < relativeDistance f (hadamard a) :=
          (lt_div_iff₀ hcard).mpr (hfar (hadamard a) ⟨a, ha, rfl⟩)
        exact hdist.not_ge (hnear.trans (min_le_left _ _))
      have hlarge : (2 / 3 : ℝ) ≤ decoder a := by
        rw [hBV a]
        have hclose : relativeDistance f (hadamard a) ≤ 1 / 12 :=
          hnear.trans (min_le_right _ _)
        have hbase : (5 / 6 : ℝ) ≤ 1 - 2 * relativeDistance f (hadamard a) := by linarith
        exact (by norm_num : (2 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 2).trans
          (pow_le_pow_left₀ (by norm_num) hbase 2)
      have hrest : (∑ b ∈ messages, decoder b) ≤ 1 - decoder a := by
        have hsubset : messages ⊆ Finset.univ.erase a := by
          intro b hb
          exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hb), Finset.mem_univ _⟩
        calc
          _ ≤ ∑ b ∈ Finset.univ.erase a, decoder b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset fun b _ _ => hMass b
          _ = _ := by
            have h := Finset.sum_erase_add Finset.univ decoder (Finset.mem_univ a)
            rw [hnorm] at h
            linarith only [h]
      have hbound : (∑ b ∈ messages, decoder b) ≤ 1 / 3 := by linarith only [hrest, hlarge]
      exact (mul_le_mul_of_nonneg_right hpass.2 hsum0).trans (by rwa [one_mul])

/-- For independent trials, an upper bound on one success multiplies along the
all-success branch. This rational estimate also applies at either endpoint. -/
private theorem all_trials_bound (p δ : ℝ) (k : ℕ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (htrial : p ≤ 1 - δ) :
    p ^ k * (1 + k * δ) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ
      have hs : 0 ≤ 1 + ((k : ℝ) + 1) * δ := by positivity
      have hstep : p * (1 + ((k : ℝ) + 1) * δ) ≤ 1 + k * δ := by
        calc
          _ ≤ (1 - δ) * (1 + ((k : ℝ) + 1) * δ) :=
            mul_le_mul_of_nonneg_right htrial hs
          _ ≤ _ := by nlinarith only [sq_nonneg δ, mul_nonneg hk hδ]
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg hp.1 _)).trans ih

/-- Lemma 3.3 of [BuhrmanFortnowNewmanRoehrig2002], with independent
linearity trials and a fresh decoder. A lower bound `δ` on single-trial
rejection is enough for the same run to achieve error at most one third and
use at most `3 * ⌈2/δ⌉ + 1` oracle calls. The single-trial and decoder
laws are hypotheses. -/
theorem amplified_hadamard_tester {n : ℕ} (messages : Finset (Word n))
    (f : Word n → Bool) (ε δ p : ℝ) (decoder : Word n → ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hMass : ∀ a, 0 ≤ decoder a) (hnorm : ∑ a, decoder a = 1)
    (hcomplete : ∀ a, f = hadamard a → p = 1)
    (htrial : (∀ a, min ε (1 / 12) < relativeDistance f (hadamard a)) → p ≤ 1 - δ)
    (hBV : ∀ a, decoder a = (1 - 2 * relativeDistance f (hadamard a)) ^ 2) :
    let k := ⌈2 / δ⌉₊
    let accept := acceptProb messages (p ^ k) decoder
    (f ∈ codeProperty messages → accept = 1) ∧
    (Far (codeProperty messages) ε f → accept ≤ 1 / 3) ∧
    (queryCount k : ℝ) ≤ 6 / δ + 4 := by
  dsimp only
  let k := ⌈2 / δ⌉₊
  have hlinear (hfar : ∀ a, min ε (1 / 12) < relativeDistance f (hadamard a)) :
      p ^ k ≤ 1 / 3 := by
    have hk : 2 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (2 / δ))
    have hmul := all_trials_bound p δ k hp hδ.le (htrial hfar)
    have hthree : p ^ k * 3 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hk]) (pow_nonneg hp.1 _)).trans hmul
    linarith only [hthree]
  obtain ⟨hyes, hno⟩ := hadamard_tester_correct messages f ε (p ^ k) decoder
    ⟨pow_nonneg hp.1 _, pow_le_one₀ hp.1 hp.2⟩ hMass hnorm
    (fun a h => by rw [hcomplete a h, one_pow]) hlinear hBV
  refine ⟨hyes, hno, ?_⟩
  have hk : (k : ℝ) < 2 / δ + 1 :=
    Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) / δ by positivity)
  change (queryCount k : ℝ) ≤ 6 / δ + 4
  simp only [queryCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show (6 : ℝ) / δ = 3 * (2 / δ) by rw [← mul_div_assoc]; norm_num]
  linarith only [hk]

end Qatlib.Papers.QuantumProp02
