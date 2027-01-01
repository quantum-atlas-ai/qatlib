/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Extensions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading off both cyclic autocorrelations from the six equations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



theorem folded (i : Fin 6) : fold (front i) = i := by
  ext
  exact Nat.mod_eq_of_lt i.isLt

theorem front_plus (v : Vec) (i : Fin 6) : plus v (front i) = v i := by
  rw [plus, folded]

theorem front_minus (v : Vec) (i : Fin 6) : minus v (front i) = v i := by
  rw [minus, ite_eq_left (show (front i).val < 6 from i.isLt), folded]

theorem combined (v : Vec) (k : Fin 6) :
    corr (plus v) (plus v) (front k) + corr (minus v) (minus v) (front k) = 4 * pair v v k := by
  rw [half_corr (plus v) 1 (fun i => by rw [plus_half, one_mul]) (by norm_num),
    half_corr (minus v) (-1) (fun i => by rw [minus_half, neg_one_mul]) (by norm_num),
    ← mul_add, ← sum_add_distrib, pair, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  have hi : (front i + front k).val = i.val + k.val :=
    Nat.mod_eq_of_lt (by omega : i.val+k.val < 12)
  rw [front_plus, front_minus, plus, minus]
  split
  next h =>
    have hh : i.val + k.val < 6 := by omega
    have he : fold (front i + front k) = ⟨i.val+k.val, hh⟩ := by
      ext
      rw [fold]
      simp only [hi, Nat.mod_eq_of_lt hh]
    rw [he, dite_eq_left hh]
    ring
  next h =>
    rw [dite_eq_right (by omega)]
    ring

theorem reflected (v : Vec) (k : Fin 6) (hk : k.val ≠ 0) :
    corr (plus v) (plus v) (front k) - corr (minus v) (minus v) (front k) =
      4 * pair v v ⟨6-k.val, by omega⟩ := by
  have he : front ⟨6-k.val, by omega⟩ = -front k + 6 := by
    have hh : ∀ i : Fin 6, ∀ hi : i.val ≠ 0, front ⟨6-i.val, by omega⟩ = -front i+6 :=
      by decide +kernel
    exact hh k hk
  rw [← combined, he,
    offset_half _ _ 1 (fun i => by rw [plus_half, one_mul]),
    offset_half _ _ (-1) (fun i => by rw [minus_half, neg_one_mul]),
    symmetric _ _ (-front k), symmetric (minus v) _ (-front k)]
  simp [sub_eq_add_neg]

theorem zero_shift (v : Vec) (hv : Valid v) :
    corr (plus v) (plus v) 0 = 2 ∧ corr (minus v) (minus v) 0 = 2 := by
  have ht := hv 0
  simp [pair, target] at ht
  rw [half_corr (plus v) 1 (fun i => by rw [plus_half, one_mul]) (by norm_num),
    half_corr (minus v) (-1) (fun i => by rw [minus_half, neg_one_mul]) (by norm_num)]
  simp only [add_zero, front_plus, front_minus]
  constructor <;> linarith

end Qatlib.Papers.OrderedInsert99.MainResults.Six
