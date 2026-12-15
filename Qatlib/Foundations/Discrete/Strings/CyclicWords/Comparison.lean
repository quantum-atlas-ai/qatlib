/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Basic

@[expose] public section

/-!
# Lexicographic comparison of cyclic substrings

The index of a symbol at offset `j` from start `i` is `(i + j) mod n`.
For equal-length words, the common prefix either reaches the entire word,
or its length gives the first mismatch. The latter position decides the
comparison in [WangYing23], Algorithm 3.
-/

namespace Qatlib.Foundations.CyclicWords.Comparison

variable {α : Type*} {n : ℕ}

/-- A cyclic prefix of arbitrary requested length at a legal start. -/
def cyclicPrefix (word : Fin n → α) (start : Fin n) (width : ℕ) : Fin width → α :=
  fun j => word ⟨(start.val + j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩

/-- A rotation is the full-length cyclic prefix. -/
def rotation (word : Fin n → α) (start : Fin n) : Fin n → α := cyclicPrefix word start n

/-- Pointwise equality on the prefix of length `d`. -/
def Agrees (a b : Fin n → α) (d : ℕ) : Prop := ∀ i : Fin n, i.val < d → a i = b i

instance instAgreesDecidable [DecidableEq α] (a b : Fin n → α) (d : ℕ) :
    Decidable (Agrees a b d) := by
  unfold Agrees
  infer_instance

/-- The greatest agreeing prefix length. -/
def lcp [DecidableEq α] (a b : Fin n → α) : ℕ := Nat.findGreatest (Agrees a b) n

/-- The common prefix is within the word length. -/
theorem lcp_le [DecidableEq α] (a b : Fin n → α) : lcp a b ≤ n := Nat.findGreatest_le n

/-- All characters before the LCP endpoint agree. -/
theorem agrees_lcp [DecidableEq α] (a b : Fin n → α) : Agrees a b (lcp a b) :=
  Nat.findGreatest_spec (Nat.zero_le n) (fun _ hi => (Nat.not_lt_zero _ hi).elim)

/-- If the LCP ends before the word ends, the endpoint is the first unequal symbol. -/
theorem lcp_endpoint_ne [DecidableEq α] (a b : Fin n → α) (h : lcp a b < n) :
    a ⟨lcp a b, h⟩ ≠ b ⟨lcp a b, h⟩ := by
  intro he
  have ha : Agrees a b (lcp a b + 1) := by
    intro i hi
    by_cases hs : i.val < lcp a b
    · exact agrees_lcp a b i hs
    · have ei : i = ⟨lcp a b, h⟩ := Fin.ext (by dsimp; omega)
      simpa only [ei] using he
  have hbad : lcp a b + 1 ≤ lcp a b := Nat.le_findGreatest (by omega) ha
  omega

/-- Equal full words are exactly those with a full-length common prefix. -/
theorem lcp_eq_length_iff [DecidableEq α] (a b : Fin n → α) : lcp a b = n ↔ a = b := by
  constructor
  · intro h
    funext i
    exact agrees_lcp a b i (h.symm ▸ i.isLt)
  · rintro rfl
    exact Nat.findGreatest_eq (fun _ _ => rfl)

/-- A leftmost mismatch at which the first word has the smaller symbol. -/
def LexLess [LT α] (a b : Fin n → α) : Prop :=
  ∃ k : Fin n, Agrees a b k.val ∧ a k < b k

/-- An exact comparison by LCP, returning false on equality. -/
def lessByPrefix [LinearOrder α] (a b : Fin n → α) : Bool :=
  if h : lcp a b < n then decide (a ⟨lcp a b, h⟩ < b ⟨lcp a b, h⟩) else false

/-- The LCP comparison implements strict lexicographic order. -/
theorem lessByPrefix_iff [LinearOrder α] (a b : Fin n → α) :
    lessByPrefix a b = true ↔ LexLess a b := by
  unfold lessByPrefix
  split
  · rename_i hs
    constructor
    · intro h
      exact ⟨⟨lcp a b, hs⟩, agrees_lcp a b, of_decide_eq_true h⟩
    · rintro ⟨k, hk, hlt⟩
      have hleft : ¬k.val < lcp a b := fun hi => (ne_of_lt hlt) (agrees_lcp a b k hi)
      have hright : ¬lcp a b < k.val := fun hi => lcp_endpoint_ne a b hs (hk ⟨lcp a b, hs⟩ hi)
      have he : k = ⟨lcp a b, hs⟩ := Fin.ext (by dsimp; omega)
      rw [he] at hlt
      exact decide_eq_true hlt
  · rename_i hs
    have he : a = b := (lcp_eq_length_iff a b).mp (by have := lcp_le a b; omega)
    subst b
    simp [LexLess]

/-- Preference compares rotations first, using the smaller offset on a tie. -/
def Preferred [LinearOrder α] (word : Fin n → α) (i j : Fin n) : Prop :=
  LexLess (rotation word i) (rotation word j) ∨ (rotation word i = rotation word j ∧ i ≤ j)

/-- The executable offset comparator includes the source's tie rule. -/
def preferredByPrefix [LinearOrder α] (word : Fin n → α) (i j : Fin n) : Bool :=
  if lcp (rotation word i) (rotation word j) = n then decide (i ≤ j)
  else lessByPrefix (rotation word i) (rotation word j)

/-- The comparator implements rotation preference including minimum-index ties. -/
theorem preferredByPrefix_iff [LinearOrder α] (word : Fin n → α) (i j : Fin n) :
    preferredByPrefix word i j = true ↔ Preferred word i j := by
  unfold preferredByPrefix Preferred
  split
  · rename_i he
    have hrot := (lcp_eq_length_iff _ _).mp he
    simp [hrot, LexLess]
  · rename_i he
    have hne : rotation word i ≠ rotation word j := fun h => he ((lcp_eq_length_iff _ _).mpr h)
    simp [lessByPrefix_iff, hne]

end Qatlib.Foundations.CyclicWords.Comparison
