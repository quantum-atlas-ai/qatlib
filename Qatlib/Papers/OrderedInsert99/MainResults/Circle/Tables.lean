/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.RowValues
public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Equivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Invariant algorithms and alternating cosine rows for arbitrary query counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k : ℕ}


/-- The two entire coefficient tables in (4.32)–(4.40). Consecutive
rows share B at odd indices and A at even indices. -/
def cosineTables (n k : ℕ) : Prop :=
  ∃ a b : ℕ → Fin n → ℝ,
    a 0 = startA n ∧ b 0 = startB n ∧ a k = 0 ∧ b k = 0 ∧
    (∀ t ∈ Icc 0 k, separated (a t) (b t)) ∧
    (∀ t ∈ Icc 1 k, if 2 ∣ t then a t = a (t-1) else b t = b (t-1)) ∧
    (∀ t ∈ Icc 0 k, ∀ θ ∈ Set.Icc 0 pi, 0 ≤ 1 + series (a t) θ + series (b t) θ)

variable [NeZero n]

theorem to_tables (hp : exactTIProgram n k) : cosineTables n k := by
  obtain ⟨q, h₀, hk, hc, hm, hn⟩ := hp
  replace hk := (terminal_iff _).mp hk
  refine ⟨fun t => symmetricRow (q t), fun t => differenceRow (q t),
    ?_, ?_, ?_, ?_, fun t _ => separate (q t), ?_, ?_⟩
  · simp only [h₀, (initial_rows n).1]
  · simp only [h₀, (initial_rows n).2]
  · simp only [hk, (end_rows n).1]
  · simp only [hk, (end_rows n).2]
  · intro t ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp ht
    exact (match_rows t (hc t (mem_Icc.mpr ⟨Nat.zero_le _, hu⟩))
      (hc (t-1) (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩))).mp (hm t ht)
  · intro t ht
    apply (rows_positive (separate (q t))).mp
    rw [merge_separated (hc t ht)]
    exact hn t ht

theorem of_tables (hp : cosineTables n k) : exactTIProgram n k := by
  obtain ⟨a,b,ha,hb,hak,hbk,hs,hm,hn⟩ := hp
  let q := fun t => mergeRows (a t) (b t)
  have hc : ∀ t, q t 0 = 1 := fun _ => by simp [q, mergeRows]
  refine ⟨q, ?_, (terminal_iff _).mpr ?_, fun t _ => hc t, ?_, ?_⟩
  · dsimp only [q]
    rw [ha, hb, ← (initial_rows n).1, ← (initial_rows n).2]
    exact merge_separated (initial_zero n)
  · dsimp only [q]
    rw [hak, hbk]
    simpa only [(end_rows n).1, (end_rows n).2] using
      (merge_separated (u := last n) (by simp [last]))
  · intro t ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp ht
    have now := recover_rows (hs t (mem_Icc.mpr ⟨Nat.zero_le _, hu⟩))
    have prev := recover_rows (hs (t-1) (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩))
    apply (match_rows t (hc t) (hc (t-1))).mpr
    simp only [q, now.1, now.2, prev.1, prev.2]
    exact hm t ht
  · intro t ht
    exact (rows_positive (hs t ht)).mpr (hn t ht)

/-- The half-circle constraints characterize the original invariant
query model for every length, including zero queries. -/
theorem cosine_equivalence (n k : ℕ) [NeZero n] :
    ExactInvariantAlgorithm n k ↔ cosineTables n k :=
  (Momentum.program_iff n k).trans ⟨to_tables, of_tables⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
