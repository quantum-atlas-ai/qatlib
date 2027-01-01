/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.ConvCor

@[expose] public section

/-!
# Gevrey weights including the zero shift

The endpoint terms in [ElgartHagedorn2012SwitchAdiab, Appendix V] matter
when a shift vanishes. We use the two neighbours of the central binomial
term for a sharper interior bound. This will allow the coefficient estimate
to keep the constants in (III.1) without assuming (V.12) or (V.13).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Weights

open Finset

/-- The Gevrey weight at integer order d is d raised to βd. Its value at order zero is one. -/
def growth (β : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (β * d)

/-- The zero order has unit weight for every real exponent. -/
@[simp] theorem growth_zero (β : ℝ) : growth β 0 = 1 := by simp [growth]

/-- All Gevrey weights are positive, including the constant term. -/
theorem growth_pos (β : ℝ) (d : ℕ) : 0 < growth β d := by
  cases d with
  | zero => simp
  | succ d => unfold growth; positivity

/-- The weights multiply when their exponents add. -/
theorem growth_add (a b : ℝ) (m : ℕ) :
    growth (a + b) m = growth a m * growth b m := by
  cases m with
  | zero => simp
  | succ m => unfold growth; rw [add_mul, Real.rpow_add (by positivity)]

private theorem neighbour (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((i + j).choose i : ℝ) * i ^ i * j ^ j ≤
      2 * (((i + j).choose (i - 1) : ℝ) * i ^ (i - 1) * j ^ (j + 1)) := by
  obtain _ | i := i
  · omega
  have h := Nat.choose_succ_right_eq (i + 1 + j) i
  rw [show i + 1 + j - i = j + 1 by omega] at h
  have hc : ((i + 1 + j).choose (i + 1) : ℝ) * (↑(i + 1 : ℕ) : ℝ) =
      ((i + 1 + j).choose i : ℝ) * (↑(j + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hb : (↑(j + 1 : ℕ) : ℝ) ≤ 2 * j := by exact_mod_cast (show j + 1 ≤ 2 * j by omega)
  rw [Nat.add_sub_cancel, pow_succ _ j, pow_succ _ i]
  calc
    _ = (((i + 1 + j).choose (i + 1) : ℝ) * (↑(i + 1 : ℕ) : ℝ)) *
        ((↑(i + 1 : ℕ) : ℝ) ^ i * j ^ j) := by ring
    _ ≤ (((i + 1 + j).choose i : ℝ) * (2 * j)) *
        ((↑(i + 1 : ℕ) : ℝ) ^ i * j ^ j) := by rw [hc]; gcongr
    _ = _ := by ring

private theorem middle (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((i + j).choose i : ℝ) * (i : ℝ) ^ i * (j : ℝ) ^ j ≤
      (1 / 2) * ((↑(i + j : ℕ) : ℝ) ^ (i + j)) := by
  let t (k : ℕ) := (i : ℝ) ^ k * (j : ℝ) ^ (i + j - k) * ((i + j).choose k : ℝ)
  have h₁ : t i ≤ 2 * t (i - 1) := by
    dsimp only [t]
    rw [show i + j - (i - 1) = j + 1 by omega, show i + j - i = j by omega]
    convert neighbour i j hi hj using 1 <;> ring
  have h₂ : t i ≤ 2 * t (i + 1) := by
    have h := neighbour j i hj hi
    rw [Nat.add_comm j i, ← Nat.choose_symm_add (a := i) (b := j),
      ← Nat.choose_symm (show j - 1 ≤ i + j by omega),
      show i + j - (j - 1) = i + 1 by omega] at h
    dsimp only [t]
    rw [show i + j - (i + 1) = j - 1 by omega, show i + j - i = j by omega]
    convert h using 1 <;> ring
  have hs : t (i - 1) + (t i + t (i + 1)) ≤ (↑(i + j : ℕ) : ℝ) ^ (i + j) := by
    have hs : ({i - 1, i, i + 1} : Finset ℕ) ⊆ range (i + j + 1) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rw [mem_range]
      omega
    have hb := sum_le_sum_of_subset_of_nonneg (f := t) hs
      (fun k _ _ => by dsimp only [t]; positivity)
    rw [sum_insert (by simp; omega : i - 1 ∉ ({i, i + 1} : Finset ℕ)),
      sum_insert (by simp : i ∉ ({i + 1} : Finset ℕ)), sum_singleton] at hb
    rw [Nat.cast_add, add_pow]
    exact hb
  have he : ((i + j).choose i : ℝ) * (i : ℝ) ^ i * (j : ℝ) ^ j = t i := by
    dsimp only [t]
    rw [show i + j - i = j by omega]
    ring
  rw [he]
  linarith

private theorem unscaled (i j : ℕ) :
    ((i + j).choose i : ℝ) * (i : ℝ) ^ i * (j : ℝ) ^ j ≤
      (↑(i + j : ℕ) : ℝ) ^ (i + j) := by
  by_cases hi : i = 0
  · simp [hi]
  by_cases hj : j = 0
  · simp [hj]
  exact (middle i j (by omega) (by omega)).trans
    (mul_le_of_le_one_left (by positivity) (by norm_num))

private theorem split_small (i j : ℕ) (hij : i ≤ j) :
    (i : ℝ) ^ i * (j : ℝ) ^ j ≤
      (1 / 4 : ℝ) ^ i * (↑(i + j : ℕ) : ℝ) ^ (i + j) := by
  have hp : (i : ℝ) * j ≤ (1 / 4 : ℝ) * ((i : ℝ) + j) ^ 2 := by
    nlinarith [sq_nonneg ((i : ℝ) - j)]
  calc
    _ = ((i : ℝ) * j) ^ i * (j : ℝ) ^ (j - i) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
    _ ≤ ((1 / 4 : ℝ) * ((i : ℝ) + j) ^ 2) ^ i * ((i : ℝ) + j) ^ (j - i) := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.cast_add,
        show 2 * i + (j - i) = i + j by omega]

private theorem split_core (i j : ℕ) :
    (i : ℝ) ^ i * (j : ℝ) ^ j ≤
      (1 / 4 : ℝ) ^ min i j * (↑(i + j : ℕ) : ℝ) ^ (i + j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h]
    exact split_small i j h
  · rw [min_eq_right h, mul_comm, Nat.add_comm i j]
    exact split_small j i h

private theorem from_unit (β c : ℝ) (hβ : 1 ≤ β) (hc : 0 ≤ c) (i j : ℕ)
    (h : ((i + j).choose i : ℝ) * (i : ℝ) ^ i * (j : ℝ) ^ j ≤
      c * (↑(i + j : ℕ) : ℝ) ^ (i + j)) :
    ((i + j).choose i : ℝ) * growth β i * growth β j ≤
      c * ((4 : ℝ) ^ (-(β - 1))) ^ min i j * growth β (i + j) := by
  have hb : 0 ≤ β - 1 := by linarith
  have hw (d : ℕ) : growth β d =
      (d : ℝ) ^ d * ((d : ℝ) ^ d) ^ (β - 1) := by
    calc
      _ = growth (1 + (β - 1)) d := by rw [show 1 + (β - 1) = β by ring]
      _ = _ := by
        rw [growth_add, growth, growth, one_mul, Real.rpow_natCast, mul_comm (β - 1),
          Real.rpow_natCast_mul (by positivity)]
  have hq : ((1 / 4 : ℝ) ^ min i j) ^ (β - 1) =
      ((4 : ℝ) ^ (-(β - 1))) ^ min i j := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
      one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  calc
    _ = (((i + j).choose i : ℝ) * (i : ℝ) ^ i * (j : ℝ) ^ j) *
        ((i : ℝ) ^ i * (j : ℝ) ^ j) ^ (β - 1) := by
      rw [hw, hw, Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ (c * (↑(i + j : ℕ) : ℝ) ^ (i + j)) *
        ((1 / 4 : ℝ) ^ min i j * (↑(i + j : ℕ) : ℝ) ^ (i + j)) ^ (β - 1) :=
      mul_le_mul h (Real.rpow_le_rpow (by positivity) (split_core i j) hb)
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), hq, hw]
      ring

/-- The binomial Gevrey bound of (V.1) also holds when both index shifts vanish. -/
theorem pair (β : ℝ) (hβ : 1 ≤ β) (i j : ℕ) :
    ((i + j).choose i : ℝ) * growth β i * growth β j ≤
      ((4 : ℝ) ^ (-(β - 1))) ^ min i j * growth β (i + j) := by
  simpa only [one_mul] using
    from_unit β 1 hβ (by norm_num) i j (by simpa using unscaled i j)

/-- For exponent at least two and two strictly positive indices, the binomial term
is at most half the total weight times 4 to the negative smaller index. -/
theorem interior (β : ℝ) (hβ : 2 ≤ β) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((i + j).choose i : ℝ) * growth β i * growth β j ≤
      1 / 2 * (1 / 4 : ℝ) ^ min i j * growth β (i + j) := by
  have hq : (4 : ℝ) ^ (-(β - 1)) ≤ 1 / 4 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (from_unit β (1 / 2) (by linarith) (by norm_num) i j (middle i j hi hj)).trans ?_
  have hw := growth_pos β (i + j)
  gcongr

end Qatlib.Papers.SwitchAdiab12.MainResults.Weights
