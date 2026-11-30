/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Substrings and longest common extensions

Slices use clipped half-open intervals. Longest common extensions compare letters
starting at two zero-based offsets and end at the first mismatch or boundary.
A periodic interval can be compared with another interval of the same period using
one synchronized residue sample per position class in the comparison window.
-/

namespace Qatlib.Concepts.StringQuery.SubstringLce

variable {A : Type*}

/-- The slice starting at `start`, clipped to at most `width` letters. -/
def slice (w : List A) (start width : ℕ) : List A :=
  (w.drop start).take width

/-- A slice contains the smaller of the requested width and the remaining length. -/
theorem slice_length (w : List A) (start width : ℕ) :
    (slice w start width).length = min width (w.length - start) := by
  simp [slice]

/-- Within the requested width, a slice reads the corresponding original address. -/
theorem slice_get_elem (w : List A) (start width j : ℕ) (hj : j < width) :
    (slice w start width)[j]? = w[start + j]? := by
  simp [slice, List.getElem?_drop, hj]

/-- Genuine letter agreement at each offset of a prefix. Two missing letters do not agree. -/
def AgreesFor (x y : List A) (i j width : ℕ) : Prop :=
  ∀ k < width, ∃ a : A, x[i + k]? = some a ∧ y[j + k]? = some a

/-- Agreement survives shortening the comparison interval. -/
theorem agrees_for_mono {x y : List A} {i j k l : ℕ}
    (h : AgreesFor x y i j l) (hkl : k ≤ l) : AgreesFor x y i j k :=
  fun t ht => h t (Nat.lt_of_lt_of_le ht hkl)

/-- A nonempty matching interval has a common first letter and matching tails. -/
theorem agrees_for_succ_iff (x y : List A) (i j k : ℕ) :
    AgreesFor x y i j (k + 1) ↔
      (∃ a : A, x[i]? = some a ∧ y[j]? = some a) ∧ AgreesFor x y (i + 1) (j + 1) k := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    intro t ht
    simpa only [Nat.add_right_comm, Nat.add_assoc] using h (t + 1) (by omega)
  · rintro ⟨head, tail⟩ t ht
    cases t with
    | zero => simpa using head
    | succ t =>
      simpa only [Nat.add_right_comm, Nat.add_assoc] using tail t (by omega)

/-- Inspect at most `fuel` pairs of letters and count the initial equal pairs. -/
def lceWithin [DecidableEq A] (x y : List A) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, i, j =>
    match x[i]?, y[j]? with
    | some a, some b => if a = b then lceWithin x y fuel (i + 1) (j + 1) + 1 else 0
    | _, _ => 0

/-- The bounded scan reaches precisely the admissible prefix lengths within its fuel. -/
theorem le_lce_within_iff [DecidableEq A] (x y : List A) (fuel i j k : ℕ) :
    k ≤ lceWithin x y fuel i j ↔ k ≤ fuel ∧ AgreesFor x y i j k := by
  induction fuel generalizing i j k with
  | zero =>
    cases k <;> simp [lceWithin, AgreesFor]
  | succ fuel ih =>
    cases k with
    | zero => simp [AgreesFor]
    | succ k =>
      rw [agrees_for_succ_iff]
      cases hx : x[i]? with
      | none => simp [lceWithin, hx]
      | some a =>
        cases hy : y[j]? with
        | none => simp [lceWithin, hx, hy]
        | some b =>
          by_cases hab : a = b
          · subst b
            simp [lceWithin, hx, hy, ih, Nat.succ_le_succ_iff]
          · simp [lceWithin, hx, hy, hab, eq_comm (a := b)]

/-- The common extension scans only the shorter of the two remaining suffixes. -/
def lce [DecidableEq A] (x y : List A) (i j : ℕ) : ℕ :=
  lceWithin x y (min (x.length - i) (y.length - j)) i j

/-- The longest common extension bounds exactly the lengths of genuine matching prefixes. -/
theorem le_lce_iff [DecidableEq A] (x y : List A) (i j k : ℕ) :
    k ≤ lce x y i j ↔ AgreesFor x y i j k := by
  rw [lce, le_lce_within_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨a, ha, hb⟩ := h k (Nat.lt_succ_self k)
    have hi : i + k < x.length := by
      by_contra! bound
      simp [List.getElem?_eq_none (Nat.le_of_not_gt bound)] at ha
    have hj : j + k < y.length := by
      by_contra! bound
      simp [List.getElem?_eq_none (Nat.le_of_not_gt bound)] at hb
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- Two extensions through a common suffix agree at least to the shorter length. -/
theorem min_lce_le_lce [DecidableEq A] (x y z : List A) (i j k : ℕ) :
    min (lce x y i j) (lce y z j k) ≤ lce x z i k := by
  apply (le_lce_iff ..).mpr
  intro t ht
  have hxy := (le_lce_iff x y i j _).mp (Nat.min_le_left (lce x y i j) (lce y z j k))
  have hyz := (le_lce_iff y z j k _).mp (Nat.min_le_right (lce x y i j) (lce y z j k))
  obtain ⟨a, ha, hb⟩ := hxy t ht
  obtain ⟨b, hb', hc⟩ := hyz t ht
  rw [hb] at hb'
  cases hb'
  exact ⟨a, ha, hc⟩

/-- An extension never increases when both lists are clipped to a common width. -/
theorem lce_slice_le [DecidableEq A] (x y : List A) (i j width : ℕ) :
    lce (slice x i width) (slice y j width) 0 0 ≤ lce x y i j := by
  apply (le_lce_iff ..).mpr
  intro t ht
  obtain ⟨a, ha, hb⟩ := (le_lce_iff ..).mp
    (Nat.le_refl (lce (slice x i width) (slice y j width) 0 0)) t ht
  simp only [Nat.zero_add] at ha hb
  have hw : t < width := by
    by_contra! h
    have hs : (slice x i width).length ≤ t := by
      rw [slice_length]
      exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_not_gt h)
    simp [List.getElem?_eq_none hs] at ha
  rw [slice_get_elem x i width t hw] at ha
  rw [slice_get_elem y j width t hw] at hb
  exact ⟨a, ha, hb⟩

/-- When either starting address is beyond its last letter, the extension has length zero. -/
theorem lce_eq_zero_of_boundary [DecidableEq A] (x y : List A) (i j : ℕ)
    (h : x.length ≤ i ∨ y.length ≤ j) : lce x y i j = 0 := by
  rcases h with h | h
  · simp [lce, Nat.sub_eq_zero_of_le h, lceWithin]
  · simp [lce, Nat.sub_eq_zero_of_le h, lceWithin]

/-- An actual in-range interval is periodic if a positive step preserves every
letter for which both positions lie in the interval. -/
def PeriodOn (w : List A) (start width step : ℕ) : Prop :=
  start + width ≤ w.length ∧ 0 < step ∧
    ∀ t, t + step < width → w[start + t]? = w[start + (t + step)]?

/-- Every subinterval inherits the period of the containing interval. -/
theorem period_on_subinterval {w : List A} {start width step offset len : ℕ}
    (h : PeriodOn w start width step) (hl : offset + len ≤ width) :
    PeriodOn w (start + offset) len step := by
  refine ⟨by have := h.1; omega, h.2.1, ?_⟩
  intro t ht
  simpa only [Nat.add_assoc] using h.2.2 (offset + t) (by omega)

/-- Starting at a sample position, any number of in-range period steps preserves its letter. -/
theorem period_on_translate {w : List A} {start width step t turns : ℕ}
    (h : PeriodOn w start width step) (ht : t + turns * step < width) :
    w[start + t]? = w[start + (t + turns * step)]? := by
  induction turns with
  | zero => simp
  | succ turns ih =>
    have hn : t + turns * step + step < width := by
      simpa [Nat.succ_mul, Nat.add_assoc] using ht
    rw [ih (by omega), h.2.2 (t + turns * step) hn]
    simp only [Nat.succ_mul, Nat.add_assoc]

/-- Every address in the interval reads the letter of its residue sample. -/
theorem period_on_sample {w : List A} {start width step t : ℕ}
    (h : PeriodOn w start width step) (ht : t < width) :
    w[start + t]? = w[start + t % step]? := by
  have he : t % step + t / step * step = t := by
    simpa only [Nat.mul_comm (t / step) step] using Nat.mod_add_div t step
  have hr : t % step + t / step * step < width := by simpa only [he] using ht
  have hp := period_on_translate h hr
  simpa only [he] using hp.symm

/-- With synchronized starts and the same positive period, agreeing in-range
residue samples force agreement at every address of the comparison window. -/
theorem agrees_for_of_period_samples {x y : List A} {i j width step : ℕ}
    (hx : PeriodOn x i width step) (hy : PeriodOn y j width step)
    (hs : ∀ r < min step width, ∃ a : A, x[i + r]? = some a ∧ y[j + r]? = some a) :
    AgreesFor x y i j width := by
  intro t ht
  have hr : t % step < min step width :=
    Nat.lt_min.mpr ⟨Nat.mod_lt _ hx.2.1, Nat.lt_of_le_of_lt (Nat.mod_le ..) ht⟩
  obtain ⟨a, ha, hb⟩ := hs _ hr
  exact ⟨a, (period_on_sample hx ht).trans ha, (period_on_sample hy ht).trans hb⟩

end Qatlib.Concepts.StringQuery.SubstringLce
