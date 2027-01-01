/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Bound

@[expose] public section

/-!
# A checked integer multiplier for the nonnegativity certificate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

variable {n j B : ℕ}

/-- Verify all absolute coefficient bounds before decoding. -/
def fits (v : ℕ → ℤ) (V : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => fits v V m && decide (-(V:ℤ) ≤ v m) && decide (v m ≤ V)

/-- The same frequency tests as in the direct autocorrelation certificate,
with a computed array of correlations. -/
def tail (w c : ℕ → ℤ) (e : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => tail w c e m &&
      decide (-(e:ℤ) ≤ w (m+1)-c (m+1)) &&
      decide (w (m+1)-c (m+1) ≤ (e:ℤ))

/-- Check the base and factor bounds, then compare decoded coefficients. -/
def check (B n V : ℕ) (w v : ℕ → ℤ) (e : ℕ) : Bool :=
  let c := entry B n V (packed B n V v)
  fits v V n && decide (2 * offset n V < B) &&
    decide (2*(n:ℤ)*e ≤ w 0-c 0) && tail w c e (n-1)

private theorem fits_ok {v : ℕ → ℤ} {V : ℕ} (h : fits v V n) (i : ℕ) (hi : i < n) :
    |v i| ≤ V := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact abs_le.mpr ⟨h.1.2,h.2⟩
    · exact ih h.1.1 hl

private theorem tail_eq (w v c : ℕ → ℤ) (e m : ℕ) (hc : ∀ j < n, c j = corr n v j)
    (hm : m < n) : tail w c e m = tailTest n w v e m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tail,tailTest,ih (by omega),hc (m+1) hm]

/-- A passing check proves the previous library certificate for precisely
the same integer polynomial and factor. -/
theorem checked (hn : 0 < n) {V e : ℕ} {w v : ℕ → ℤ}
    (h : check B n V w v e) : test n w v e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb⟩,hp⟩,ht⟩ := h
  have hc := fun j (hj : j < n) => entry_eq v V (fits_ok hf) hb hj
  rw [hc 0 hn] at hp
  rw [tail_eq w v _ e _ hc (by omega)] at ht
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hp,ht⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
