/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonlinBool08.MainResults.HiddenShift.HspCounting
public import Qatlib.Papers.NonlinBool08.MainResults.HiddenShift.Theorems
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# No-dual Fourier sampling for bent shifts

Algorithm A2 of [Roetteler2008] computes two shifted-phase functions with an
offset in the second register and measures the first register after its Walsh
transform. Each fixed offset yields the same marginal law. This lets the
sampler fix that offset, run two controlled phase queries, and perform the
same first-register measurement. Each sample gives an exactly uniform binary
frequency and the bit of its dot product with the hidden shift.

[Fixed source, pp. 10–11](https://arxiv.org/pdf/0811.3208v2#page=10).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Papers.NonlinBool08.MainResults.HiddenShift

namespace Qatlib.Papers.NonlinBool08.MainResults

/-- The measured frequency register together with its branch bit. -/
abbrev A2Register (n : ℕ) := BVec n × Bool

/-- Read a branch flag as an element of the two-element field. -/
def a2Bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A controlled phase call to the specified Boolean function at the offset input. -/
def a2Phase {n : ℕ} (f : BVec n → ZMod 2) (offset : BVec n) (branch : Bool) :
    Matrix (A2Register n) (A2Register n) ℂ :=
  Matrix.diagonal fun x => if x.2 = branch then (eps (f (x.1 + offset)) : ℂ) else 1

/-- Walsh readout on the measured vector and branch bit. -/
def a2Walsh (n : ℕ) : Matrix (A2Register n) (A2Register n) ℂ :=
  Matrix.of fun y x =>
    (Real.sqrt (Fintype.card (A2Register n)) : ℂ)⁻¹ *
    (eps (dot y.1 x.1) : ℂ) * (eps (a2Bit y.2 * a2Bit x.2) : ℂ)

/-- Execute one call to each supplied function and the source's Walsh readout. -/
def a2Sample {n : ℕ} (f g : BVec n → ZMod 2) (offset : BVec n) : QState (A2Register n) :=
  Run 1 [Step.gate (a2Walsh n)]
    (Run (a2Phase g offset true) [Step.query]
      (Run (a2Phase f offset false) [Step.query] (Uniform (A2Register n))))

private theorem a2_scale_sq (n : ℕ) :
    (Real.sqrt (Fintype.card (A2Register n)) : ℂ)⁻¹ ^ 2 =
      (((2 : ℂ) ^ n) * 2)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [A2Register, Fintype.card_prod]

private theorem a2_sample_amplitude {n : ℕ} (f g : BVec n → ZMod 2) (offset w : BVec n)
    (a : Bool) :
    a2Sample f g offset (w, a) = (((2 : ℂ) ^ n) * 2)⁻¹ *
      ((walsh (fun x => f (x + offset)) w : ℂ) +
        (eps (a2Bit a) : ℂ) * (walsh (fun x => g (x + offset)) w : ℂ)) := by
  let c := (Real.sqrt (Fintype.card (A2Register n)) : ℂ)⁻¹
  have hquery (x : BVec n) (b : Bool) :
      Run (a2Phase g offset true) [Step.query]
        (Run (a2Phase f offset false) [Step.query] (Uniform (A2Register n))) (x, b) =
        c * (eps (if b then g (x + offset) else f (x + offset)) : ℂ) := by
    cases b <;> simp [a2Phase, applyGate_diagonal, Uniform, c, mul_comm]
  simp only [a2Sample, run_gate, run_nil, ApplyGate, Matrix.mulVec, dotProduct,
    a2Walsh, Matrix.of_apply, Fintype.sum_prod_type, hquery, Fintype.sum_bool,
    a2Bit, Bool.false_eq_true, ite_false, ite_true, mul_zero, mul_one, eps_zero, Int.cast_one]
  change (∑ x : BVec n, (
      c * (eps (dot w x) : ℂ) * (eps (if a then 1 else 0) : ℂ) *
        (c * (eps (g (x + offset)) : ℂ)) +
      c * (eps (dot w x) : ℂ) * (c * (eps (f (x + offset)) : ℂ)))) = _
  rw [← a2_scale_sq n]
  change _ = c ^ 2 * _
  simp only [walsh, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The output law of the no-dual sampler for every fixed offset in the response register. -/
theorem a2_sample_born {n : ℕ} {f g : BVec n → ZMod 2} {s : BVec n}
    (hg : HidesShift f g s) (offset w : BVec n) (a : Bool) :
    BornProb (a2Sample f g offset) (w, a) =
      if a2Bit a + dot s w = 0 then ((2 : ℝ) ^ n)⁻¹ else 0 := by
  have hr : (fun x => g (x + offset)) = fun x => f (x + (offset + s)) := by
    funext x
    rw [hg.2 (x + offset), add_assoc]
  rw [BornProb, a2_sample_amplitude, hr, walsh_shift, walsh_shift]
  have hdot : dot (offset + s) w = dot offset w + dot s w := by
    exact add_dotProduct _ _ _
  rw [hdot, eps_add]
  push_cast
  have hfac :
      ((eps (dot offset w) : ℂ) * (walsh f w : ℂ) +
        (eps (a2Bit a) : ℂ) * ((eps (dot offset w) : ℂ) * (eps (dot s w) : ℂ) *
          (walsh f w : ℂ))) =
      (eps (dot offset w) : ℂ) * (walsh f w : ℂ) *
        (1 + (eps (a2Bit a + dot s w) : ℂ)) := by
    rw [eps_add, Int.cast_mul]
    ring
  rw [hfac]
  by_cases ha : a2Bit a + dot s w = 0
  · simp only [ha, eps_zero, Int.cast_one, ite_true]
    have hscale : (((2 : ℂ) ^ n) * 2)⁻¹ *
        ((eps (dot offset w) : ℂ) * (walsh f w : ℂ) * (1 + 1)) =
        ((2 : ℂ) ^ n)⁻¹ * (eps (dot offset w) : ℂ) * (walsh f w : ℂ) := by
      field_simp
      ring
    rw [hscale, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_mul, map_inv₀, map_pow, Complex.normSq_ofNat,
      Complex.normSq_intCast]
    have hw : ((walsh f w : ℤ) : ℝ) ^ 2 = (2 : ℝ) ^ n := by exact_mod_cast hg.1 w
    have he : ((eps (dot offset w) : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast eps_sq (dot offset w)
    rw [mul_pow, ← pow_two ((2 : ℝ) ^ n), ← pow_two (((eps (dot offset w) : ℤ) : ℝ)),
      ← pow_two (((walsh f w : ℤ) : ℝ)), he, hw, mul_one]
    field_simp
  · simp [ha, eps]

/-- Marginalizing the branch bit leaves the uniform frequency used by the source
linear-equation decoder. -/
theorem a2_frequency_uniform {n : ℕ} {f g : BVec n → ZMod 2} {s : BVec n}
    (hg : HidesShift f g s) (offset w : BVec n) :
    BornProb (a2Sample f g offset) (w, false) + BornProb (a2Sample f g offset) (w, true) =
      ((2 : ℝ) ^ n)⁻¹ := by
  rw [a2_sample_born hg, a2_sample_born hg]
  rcases zmod2_cases (dot s w) with h | h <;> simp [a2Bit, h, one_add_one_zmod2]

/-- Every good batch uniquely determines the shift from its observed equations. -/
theorem a2_shift_unique_on_good_batch {n k : ℕ} (x : Fin k → BVec n) (b : Fin k → Bool)
    (hx : x ∈ goodTuples (n := n) (k := k)) {s t : BVec n}
    (hs : ∀ i, a2Bit (b i) + dot s (x i) = 0)
    (ht : ∀ i, a2Bit (b i) + dot t (x i) = 0) : s = t := by
  classical
  have hgood : ¬ isBadVec x := (Finset.mem_filter.mp hx).2
  by_contra hne
  apply hgood
  refine ⟨t - s, sub_ne_zero.mpr (fun h => hne h.symm), ?_⟩
  intro i
  change dotProduct (x i) (t - s) = 0
  rw [dotProduct_sub, dotProduct_comm (x i) t, dotProduct_comm (x i) s, sub_eq_zero]
  exact add_left_cancel ((ht i).trans (hs i).symm)

/-- The number of controlled oracle calls in a batch of fresh no-dual samples. -/
def a2BatchQueries (n k : ℕ) : ℕ :=
  k * (QueryCount ([Step.query] : Circuit (A2Register n)) +
    QueryCount ([Step.query] : Circuit (A2Register n)))

/-- The product of independent marginal laws gives the counted good tuples, yielding
success probability at least one half with exactly four times the input bit count
in controlled oracle calls. -/
theorem no_dual_sample_batch {n : ℕ} {f g : BVec n → ZMod 2} {s : BVec n}
    (hn : 1 ≤ n) (hg : HidesShift f g s) (offset : BVec n) :
    (1 / 2 : ℝ) ≤
      (∑ x ∈ goodTuples (n := n) (k := 2 * n), ∏ i : Fin (2 * n),
        (BornProb (a2Sample f g offset) (x i, false) +
          BornProb (a2Sample f g offset) (x i, true))) ∧
    a2BatchQueries n (2 * n) = 4 * n := by
  constructor
  · simp_rw [a2_frequency_uniform hg]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← pow_mul, inv_pow,
      Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have h := theorem7_two_n hn
    have hr : (2 : ℝ) ^ (n * (2 * n)) ≤ 2 * (goodTuples (n := n) (k := 2 * n)).card := by
      exact_mod_cast h
    linarith
  · unfold a2BatchQueries
    change (2 * n) * (1 + 1) = _
    omega

end Qatlib.Papers.NonlinBool08.MainResults
