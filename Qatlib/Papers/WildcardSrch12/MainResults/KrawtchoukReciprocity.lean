/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WildcardSrch12.MainResults.Krawtchouk

@[expose] public section

/-!
# Krawtchouk reciprocity for the wildcard measurement

The reciprocity of the degree and evaluation index is used to pass from the Fourier sum
in the proof of Lemma 8 to its displayed probability formula.
-/

open scoped BigOperators
open Qatlib.Papers.WildcardSrch12.MainResults.KrawtchoukGramFormula

namespace Qatlib.Papers.WildcardSrch12.MainResults

private theorem choose_disjoint_order (n a b : ℕ) :
    n.choose a * (n-a).choose b = n.choose b * (n-b).choose a := by
  have h₁ := Nat.choose_mul (n := n) (k := a+b) (s := a) (by omega)
  have h₂ := Nat.choose_mul (n := n) (k := a+b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [Nat.add_sub_cancel_right] at h₂
  rw [← h₁, ← h₂, Nat.choose_symm_add]

private theorem choose_intersection_order (n a b i : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hia : i ≤ a) (hib : i ≤ b) :
    n.choose a * a.choose i * (n-a).choose (b-i) =
      n.choose b * b.choose i * (n-b).choose (a-i) := by
  rw [Nat.choose_mul hia, Nat.choose_mul hib, Nat.mul_assoc, Nat.mul_assoc]
  have e₁ : n - a = n - i - (a - i) := by omega
  have e₂ : n - b = n - i - (b - i) := by omega
  rw [e₁, e₂, choose_disjoint_order (n-i) (a-i) (b-i)]

private theorem krawtchouk_common_range (n a b : ℕ) :
    krawtchouk n b a =
      ∑ i ∈ Finset.range (min a b + 1),
        (-1 : ℤ) ^ i * (a.choose i : ℤ) * ((n-a).choose (b-i) : ℤ) := by
  unfold krawtchouk
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hsmall
  have h₁ := Finset.mem_range.mp hi
  have h₂ : ¬ i < min a b + 1 := fun h => hsmall (Finset.mem_range.mpr h)
  rw [Nat.choose_eq_zero_of_lt (show a < i by omega)]
  simp

/-- Krawtchouk reciprocity gives the change from the Fourier degree to the Hamming distance in
the displayed probability formula of Lemma 8. -/
theorem krawtchouk_reciprocity (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    (n.choose a : ℤ) * krawtchouk n b a =
      (n.choose b : ℤ) * krawtchouk n a b := by
  rw [krawtchouk_common_range n a b, krawtchouk_common_range n b a, min_comm b a,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Finset.mem_range.mp hi
  have hnat := choose_intersection_order n a b i ha hb (by omega) (by omega)
  have hint := congrArg (fun x : ℕ => (x : ℤ)) hnat
  push_cast at hint
  calc
    _ = (-1 : ℤ)^i * ((n.choose a : ℤ) * a.choose i * (n-a).choose (b-i)) := by ring
    _ = (-1 : ℤ)^i * ((n.choose b : ℤ) * b.choose i * (n-b).choose (a-i)) := by rw [hint]
    _ = _ := by ring

end Qatlib.Papers.WildcardSrch12.MainResults
