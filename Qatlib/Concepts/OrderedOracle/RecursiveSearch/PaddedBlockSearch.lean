/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Recursive search on padded insertion gaps

There are `n + 1` insertion gaps in a list of `n` items. A threshold comparison
at index `i` is true precisely when `i` lies strictly before the unknown gap.
At each level the algorithm calls a supplied exact routine on the comparisons at
the ends of equal-width blocks, then recurses in the selected block. Padding makes
all block widths powers of the branching factor.

The construction implements the iteration in [FarhiEtAl1999], Section 1, and
[ChildsLandahlParrilo2007], Section IV. Query costs are charged per invocation of
the supplied routine. Address arithmetic and access to the known padding bit
are part of the query model.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.OrderedOracle

/-- A base routine evaluated on a block-comparison oracle, with a supplied per-call
query charge and exactness on every threshold. The charge is a backend contract. -/
structure ExactThresholdRoutine (b : ℕ) where
  run : (Fin b → Bool) → Fin b
  queries : ℕ
  exactness : ∀ t : Fin b, run (fun i => decide (i < t)) = t

/-- The final address of block `i` in a partition into blocks of the given width. -/
def blockEnd (width i : ℕ) : ℕ := (i + 1) * width - 1

/-- The index returned by the recursive block search and its accumulated query
charge. At depth zero the single remaining gap needs no queries. -/
def searchPower {b : ℕ} (base : ExactThresholdRoutine b) :
    ℕ → (ℕ → Bool) → ℕ × ℕ
  | 0, _ => (0, 0)
  | d + 1, oracle =>
    let width := b ^ d
    let block := base.run (fun i => oracle (blockEnd width i))
    let offset := (block : ℕ) * width
    let result := searchPower base d (fun i => oracle (offset + i))
    (offset + result.1, base.queries + result.2)

/-- Sampling block endpoints replaces the threshold by its block quotient. -/
theorem block_end_lt_iff {width i t : ℕ} (hw : 0 < width) :
    blockEnd width i < t ↔ i < t / width := by
  have hp : 0 < (i + 1) * width := Nat.mul_pos (by omega) hw
  simp only [Nat.add_mul, Nat.one_mul] at hp
  rw [blockEnd, Nat.lt_div_iff_mul_lt hw, Nat.add_mul, Nat.one_mul]
  omega

/-- On a threshold of size `b ^ d`, the adaptive run returns the exact gap and
charges exactly one base invocation per level. -/
theorem search_power_exact {b : ℕ} (base : ExactThresholdRoutine b) (hb : 0 < b)
    (d : ℕ) (oracle : ℕ → Bool) (t : ℕ) (ht : t < b ^ d)
    (h : ∀ i < b ^ d, oracle i = decide (i < t)) :
    searchPower base d oracle = (t, base.queries * d) := by
  induction d generalizing oracle t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [searchPower, this]
  | succ d ih =>
    let w := b ^ d
    have hw : 0 < w := Nat.pow_pos hb
    have ht' : t < b * w := by simpa [w, Nat.pow_succ, Nat.mul_comm] using ht
    let q : Fin b := ⟨t / w, (Nat.div_lt_iff_lt_mul hw).2 ht'⟩
    have hcoarse : (fun i : Fin b => oracle (blockEnd w i)) =
        (fun i : Fin b => decide (i < q)) := by
      funext i
      have hi : (i : ℕ) + 1 ≤ b := i.isLt
      have hp := Nat.mul_le_mul_right w hi
      have hpos : 0 < ((i : ℕ) + 1) * w := Nat.mul_pos (by omega) hw
      have haddress : blockEnd w i < b ^ (d + 1) := by
        rw [blockEnd, Nat.pow_succ, Nat.mul_comm (b ^ d)]
        change ((i : ℕ) + 1) * w - 1 < b * w
        omega
      exact (h _ haddress).trans (decide_eq_decide.mpr (block_end_lt_iff hw))
    have hdecomp : (q : ℕ) * w + t % w = t := by
      simpa [q, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div t w
    have hlocal : ∀ i < w, oracle ((q : ℕ) * w + i) = decide (i < t % w) := by
      intro i hi
      have hq : (q : ℕ) + 1 ≤ b := q.isLt
      have hcap := Nat.mul_le_mul_right w hq
      rw [Nat.add_mul, Nat.one_mul] at hcap
      have haddress : (q : ℕ) * w + i < b ^ (d + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (b ^ d)]
        change (q : ℕ) * w + i < b * w
        omega
      exact (h _ haddress).trans (decide_eq_decide.mpr (by omega))
    simp only [searchPower, ← show w = b ^ d from rfl, hcoarse, base.exactness]
    rw [ih _ _ (Nat.mod_lt _ hw) hlocal, hdecomp, Nat.mul_succ]
    exact congrArg (fun count => (t, count)) (Nat.add_comm _ _)

/-- Extend a comparison oracle by the known false bit to the right of the list. -/
def paddedComparisons {n : ℕ} (oracle : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then oracle ⟨i, h⟩ else false

/-- Run the power-size algorithm at the least depth with room for all `n + 1`
insertion gaps. The argument is a comparison oracle on the `n` actual items. -/
def findGap {b n : ℕ} (base : ExactThresholdRoutine b) (oracle : Fin n → Bool) :
    ℕ × ℕ :=
  searchPower base (Nat.clog b (n + 1)) (paddedComparisons oracle)

/-- Finite padding preserves the true gap and gives the exact charged count
`queries * ceil(log_b (n + 1))`. In particular a list of length zero costs zero. -/
theorem find_gap_exact {b n : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (oracle : Fin n → Bool) (t : Fin (n + 1))
    (h : ∀ i : Fin n, oracle i = decide ((i : ℕ) < (t : ℕ))) :
    findGap base oracle = ((t : ℕ), base.queries * Nat.clog b (n + 1)) := by
  apply search_power_exact base (by omega)
  · exact t.isLt.trans_le (Nat.le_pow_clog hb _)
  · intro i _
    by_cases hi : i < n
    · simpa [paddedComparisons, hi] using h ⟨i, hi⟩
    · have ht := t.isLt
      simp [paddedComparisons, hi, show ¬i < (t : ℕ) by omega]

/-- On a power-size gap space, padding uses exactly the original number of levels. -/
theorem find_gap_power_exact {b n d : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (hn : n + 1 = b ^ d) (oracle : Fin n → Bool) (t : Fin (n + 1))
    (h : ∀ i : Fin n, oracle i = decide ((i : ℕ) < (t : ℕ))) :
    findGap base oracle = ((t : ℕ), base.queries * d) := by
  have hd : Nat.clog b (n + 1) = d := by rw [hn, Nat.clog_pow b d hb]
  rw [find_gap_exact base hb oracle t h, hd]

/-- Any uniform upper bound on the base charge gives the corresponding
ceiling-logarithmic upper bound on every padded search. -/
theorem find_gap_correct {b k n : ℕ} (base : ExactThresholdRoutine b) (hb : 1 < b)
    (hk : base.queries ≤ k) (oracle : Fin n → Bool) (t : Fin (n + 1))
    (h : ∀ i : Fin n, oracle i = decide (i.val < t.val)) :
    (findGap base oracle).1 = t.val ∧
    (findGap base oracle).2 ≤ k * Nat.clog b (n + 1) := by
  rw [find_gap_exact base hb oracle t h]
  exact ⟨rfl, Nat.mul_le_mul_right _ hk⟩

end Qatlib.Concepts.OrderedOracle
