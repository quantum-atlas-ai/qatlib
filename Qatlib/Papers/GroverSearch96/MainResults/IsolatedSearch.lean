/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch96.MainResults.RandomIsolation
public import Qatlib.Papers.GroverSearch96.MainResults.SearchBounds
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.NoMarkDecision.VerifiedWindow
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From random isolation to checked singleton searches

A unique lightest mark is useful even when its weight is unknown. Sweep all
levels from `0` through `n q` and run the singleton schedule independently on
each restricted predicate. The algorithm need not recognize a singleton
instance. It retains any address that passes the final membership check.

This gives an explicit implementation of the second suggestion in Section
8.3 of [Grover1996]. Its cost counts calls to the level predicates. It is
separate from the logarithmic trial bound for multiplicity bands.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch96.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.KnownCount
open scoped Classical

variable {n q : ℕ}

/-- Retain the marked addresses whose total perturbation weight is `k`. -/
def weightLevel (A : Finset (Reg n)) (w : Fin n → Fin q) (k : ℕ) : Finset (Reg n) :=
  A.filter fun x => addressWeight w x = k

/-- A unique minimum occurs in an accessible singleton level. -/
theorem singleton_weight_level (A : Finset (Reg n)) (w : Fin n → Fin q)
    (h : (lightestMarks A w).card = 1) :
    ∃ k ∈ Finset.range (n * q + 1), (weightLevel A w k).card = 1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hmem : x ∈ lightestMarks A w := by rw [hx]; simp
  obtain ⟨hm, hmin⟩ := Finset.mem_filter.mp hmem
  refine ⟨addressWeight w x, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_), ?_⟩
  · calc
      _ ≤ ∑ _i : Fin n, q := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact (w i).isLt
        · exact Nat.zero_le q
      _ = _ := by simp
  · rw [← h]
    apply congrArg Finset.card
    ext y
    simp only [weightLevel, lightestMarks, Finset.mem_filter]
    refine and_congr_right fun hy => ⟨fun he z hz => he.le.trans (hmin z hz), ?_⟩
    intro hle
    exact le_antisymm (hle x hm) (hmin y hy)

/-- The iteration count is fixed before seeing either the marks or the random weights. -/
noncomputable def isolationIterations (n : ℕ) : ℕ :=
  groverIterations (knownCountAngle ((1 : ℝ) / Fintype.card (Reg n)))

/-- Probability that all independent searches fail their final checks for fixed weights. -/
noncomputable def isolationMiss (A : Finset (Reg n)) (w : Fin n → Fin q) : ℝ :=
  ∏ k ∈ Finset.range (n * q + 1), CheckedRejectMass (weightLevel A w k) (isolationIterations n)

private theorem reject_bounds (A : Finset (Reg n)) (j : ℕ) :
    0 ≤ CheckedRejectMass A j ∧ CheckedRejectMass A j ≤ 1 := by
  obtain ⟨_, _, _, hsum, hpos, hr⟩ := search_checked_attempt Fintype.card_pos A j
  have ht : 0 ≤ ∑ i, CheckedOutputMass A j i :=
    Finset.sum_nonneg fun i _ => hpos i
  exact ⟨hr, by linarith⟩

/-- No search can pass verification at an address outside the original marked set,
including when the level predicate has no solutions or several solutions. -/
theorem weight_level_sound (A : Finset (Reg n)) (w : Fin n → Fin q)
    (k : ℕ) (x : Reg n) (hx : x ∉ A) :
    CheckedOutputMass (weightLevel A w k) (isolationIterations n) x = 0 := by
  rw [(search_checked_attempt Fintype.card_pos _ _).2.1]
  simp [weightLevel, hx]

/-- On every isolating assignment, the sweep fails with probability at most `1/N`.
No level is selected using information about the unknown set. -/
theorem isolation_miss_of_unique (hn : 0 < n) (A : Finset (Reg n)) (w : Fin n → Fin q)
    (h : (lightestMarks A w).card = 1) : isolationMiss A w ≤ 1 / (2 : ℝ) ^ n := by
  obtain ⟨k, hk, hs⟩ := singleton_weight_level A w h
  have hN : 1 < Fintype.card (Reg n) := by
    rw [card_reg]
    exact one_lt_pow₀ (by decide) hn.ne'
  have hsucc := knownCount_success Fintype.card_pos (weightLevel A w k) hs (by decide) hN
  simp only [Nat.cast_one] at hsucc
  unfold isolationMiss
  rw [← Finset.prod_erase_mul _ _ hk]
  apply le_trans (mul_le_of_le_one_left (reject_bounds _ _).1 (Finset.prod_le_one₀
    (fun _ _ => (reject_bounds _ _).1) (fun _ _ => (reject_bounds _ _).2)))
  rw [(search_checked_attempt Fintype.card_pos _ _).2.2.1, SearchState, isolationIterations]
  rw [card_reg, Nat.cast_pow, Nat.cast_ofNat] at hsucc ⊢
  linarith

/-- The mean probability of exhausting all weight levels without finding a mark
is at most the isolation failure bound plus the singleton search error. -/
theorem isolation_search_failure (hn : 0 < n) (A : Finset (Reg n)) (ha : A.Nonempty)
    (q : ℕ) (hq : 0 < q) :
    (∑ w : Fin n → Fin q, isolationMiss A w) / (q : ℝ) ^ n ≤
      (n : ℝ) / q + 1 / (2 : ℝ) ^ n := by
  have hp : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hsum : (∑ w : Fin n → Fin q, (isolationMiss A w +
      (if (lightestMarks A w).card = 1 then 1 else 0))) ≤
      ∑ _w : Fin n → Fin q, (1 + 1 / (2 : ℝ) ^ n) := by
    apply Finset.sum_le_sum
    intro w _
    split
    · rename_i h
      linarith [isolation_miss_of_unique hn A w h]
    · have hm : isolationMiss A w ≤ 1 := Finset.prod_le_one₀
        (fun _ _ => (reject_bounds _ _).1) (fun _ _ => (reject_bounds _ _).2)
      exact (add_zero _).le.trans (hm.trans (le_add_of_nonneg_right (by positivity)))
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hgood := (le_div_iff₀ hp).mp (random_isolation_probability A ha q hq)
  apply (div_le_iff₀ hp).mpr
  linarith

/-- The full sweep charges one verification per level in addition to the Grover
iterations. This statement counts Boolean queries to level-restricted oracles. -/
theorem isolation_search_queries (n q : ℕ) (hn : 0 < n) :
    let cost := ∑ _k ∈ Finset.range (n * q + 1),
      (QueryCount (LiftCircuit (SearchCircuit (Reg n) (isolationIterations n))) +
        QueryCount ([Step.query] : Circuit (Reg n × Bool)))
    cost = (n * q + 1) * (isolationIterations n + 1) ∧
      (cost : ℝ) ≤ (n * (q : ℝ) + 1) * (Real.pi / 4 * Real.sqrt (2 ^ n : ℝ) + 1) := by
  have hN : 1 < Fintype.card (Reg n) := by
    rw [card_reg]
    exact one_lt_pow₀ (by decide) hn.ne'
  have hb := knownCount_query_budget (I := Reg n) (by decide : 0 < 1) hN
  rw [Nat.cast_one, budget_rewrite] at hb
  dsimp only
  rw [(search_checked_attempt Fintype.card_pos (∅ : Finset (Reg n)) _).1,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨rfl, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity)

end Qatlib.Papers.GroverSearch96.MainResults
