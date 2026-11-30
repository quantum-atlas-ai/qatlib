/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LightConeBos22.MainResults.Model.SourceModel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite occupation-number tails

[KuwaharaVuSaito2024], Lemma 2, bounds occupation tails by moments of the
number operator. In the occupation basis only the diagonal weights of the state
enter the expectation. The optimized estimates below use a positive integer
moment order at least as large as the power in the tail observable.
See [arXiv:2206.14736v3](https://arxiv.org/abs/2206.14736v3).
-/

set_option autoImplicit false

open Qatlib.Papers.LightConeBos22.MainResults (dExpVal)

namespace Qatlib.Papers.LightConeBos22.MainResults

variable {ι : Type*} [Fintype ι]

/-- The weighted upper tail is bounded by a higher occupation moment, with the
exact inverse threshold factor from the Markov step of [KuwaharaVuSaito2024],
Lemma 2. The weights may be the diagonal entries of a mixed state. -/
public theorem occupation_tail_le_moment (w n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 ≤ n i)
    (x : ℝ) (hx : 0 < x) (p s : ℕ) (hps : p ≤ s) :
    dExpVal w (fun i => if x ≤ n i then n i ^ p else 0) ≤
      dExpVal w (fun i => n i ^ s) / x ^ (s - p) := by
  apply (le_div_iff₀ (pow_pos hx _)).2
  unfold dExpVal
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x ≤ n i
  · simp only [ite_eq_left hi]
    calc
      _ ≤ (w i * n i ^ p) * n i ^ (s - p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hi _)
          (mul_nonneg (hw i) (pow_nonneg (hn i) p))
      _ = w i * n i ^ s := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hps]
  · simpa only [ite_eq_right hi, mul_zero, zero_mul] using
      (mul_nonneg (hw i) (pow_nonneg (hn i) s))

/-- A moment at order `s` bounded by the low-density envelope gives a weighted
tail bounded by `x^p exp (-(s+1))` at every threshold above the envelope's
scale at that order. Here `a = bρ q₀` and `b = bρ ℓ^D` in Lemma 2. -/
public theorem occupation_tail_le_exp_of_moment (w n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 ≤ n i)
    (a b κ x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x)
    (p s : ℕ) (hps : p ≤ s) (hscale : a + b * (s : ℝ) ^ κ ≤ x)
    (hm : dExpVal w (fun i => n i ^ s) ≤
      Real.exp (-1) * ((a + b * (s : ℝ) ^ κ) / Real.exp 1) ^ s) :
    dExpVal w (fun i => if x ≤ n i then n i ^ p else 0) ≤
      x ^ p * Real.exp (-(s : ℝ) - 1) := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos _
  refine (occupation_tail_le_moment w n hw hn x hx p s hps).trans ?_
  apply (div_le_iff₀ (pow_pos hx _)).2
  refine hm.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hscale hexp.le) s)
    (Real.exp_pos _).le).trans_eq ?_)
  have hxpow : x ^ s = x ^ p * x ^ (s - p) := by
    rw [← pow_add, Nat.add_sub_of_le hps]
  have hexppow : (Real.exp 1) ^ s = Real.exp (s : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hexppow, hxpow, div_eq_mul_inv, ← Real.exp_neg,
    show -(s : ℝ) - 1 = -1 + -(s : ℝ) by ring, Real.exp_add]
  ring

/-- The optimized stretched-exponential bound of [KuwaharaVuSaito2024], Lemma 2,
in the range of positive optimizing orders at least `p`. The moment constant
and scale are fixed for every order, and the estimate is independent of the
size of the occupation basis. -/
public theorem occupation_tail_le_stretched_exp (w n : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 ≤ n i)
    (a b κ x : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hκ : 0 < κ)
    (hx : 0 < x) (hax : a ≤ x) (p : ℕ)
    (hm : ∀ s : ℕ, 0 < s → dExpVal w (fun i => n i ^ s) ≤
      Real.exp (-1) * ((a + b * (s : ℝ) ^ κ) / Real.exp 1) ^ s)
    (hs : 0 < ⌊((x - a) / b) ^ (1 / κ)⌋₊)
    (hp : p ≤ ⌊((x - a) / b) ^ (1 / κ)⌋₊) :
    dExpVal w (fun i => if x ≤ n i then n i ^ p else 0) ≤
      x ^ p * Real.exp (-(((x - a) / b) ^ (1 / κ))) := by
  let y := ((x - a) / b) ^ (1 / κ)
  let s := ⌊y⌋₊
  have hz : 0 ≤ (x - a) / b := div_nonneg (sub_nonneg.mpr hax) hb.le
  have hy : 0 ≤ y := Real.rpow_nonneg hz _
  have hpow : y ^ κ = (x - a) / b := by
    dsimp [y]
    rw [← Real.rpow_mul hz, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hscale : a + b * (s : ℝ) ^ κ ≤ x := by
    calc
      _ ≤ a + b * y ^ κ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg s) (Nat.floor_le hy) hκ.le) hb.le)
      _ = x := by rw [hpow, mul_div_cancel₀ _ hb.ne']; ring
  refine (occupation_tail_le_exp_of_moment w n hw hn a b κ x ha hb.le hx
    p s hp hscale (hm s hs)).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx.le p)
  linarith [Nat.lt_floor_add_one y]

end Qatlib.Papers.LightConeBos22.MainResults
