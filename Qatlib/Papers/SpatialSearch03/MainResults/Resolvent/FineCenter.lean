/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Center
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FineMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Small relative errors at the continuum critical coupling

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- The limiting first moment inherits the uniform lower bound of the
finite cubes. This gives a positive coupling without a numerical value. -/
theorem continuum_floor (d : ℕ) (hd : 3 ≤ d) :
    (8 * (d : ℝ))⁻¹ ≤ continuum d := by
  by_contra! he
  let u := (8 * (d : ℝ))⁻¹ - continuum d
  have hu : 0 < u := sub_pos.mpr he
  obtain ⟨m,hm⟩ := exists_nat_gt (3 * budget d / u)
  let n := max (d+2) m
  have hn : d+1 < n := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  have hge : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : (n:ℝ) ≤ (n:ℝ)^(d-2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hge (show 1 ≤ d-2 by omega)
  have hx := (div_lt_iff₀ hu).mp (hm.trans_le
    ((Nat.cast_le.mpr (show m ≤ n from le_max_right _ _)).trans hl))
  have hh := latSum1_ge_eighth (n:=n) (d:=d) (by omega) (by omega)
  have ht : u ≤ |latSum1 n d - continuum d| :=
    le_trans (by unfold u; linarith only [hh]) (le_abs_self _)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ht (by positivity)).trans
    (first_moment_error hd hn))) hx

/-- In four or more dimensions the finite walk time divided by n²
tends to infinity, with logarithmic growth at dimension four. -/
theorem eventually_wide (d : ℕ) (hd : 4 ≤ d) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], (B+1)*(n:ℝ)^2 ≤ width n d := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (max 1 (bound 4 * (B+1)^2)))
    refine ⟨max 2 m,?_⟩
    intro n hn inst
    have hu := hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega))
    have hl := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (NeZero.pos n))).mpr hu
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hl
    apply (ambient_four (n:=n) (by omega) h1.le).wide
    rw [Real.log_pow,Nat.cast_ofNat,mul_comm ((n:ℝ)^4)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨m,hm⟩ := exists_nat_gt (bound d * (B+1)^2)
    refine ⟨max 2 m,?_⟩
    intro n hn inst
    have hu := hm.le.trans (Nat.cast_le.mpr (show m ≤ n by omega))
    apply (ambient_high (n:=n) (d:=d) (by omega) h).wide
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (n:ℝ)^4)).trans ?_
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast (NeZero.pos n)) h

/-- For any prescribed error parameter the full fine two-pole
hypotheses eventually hold at the continuum critical point. -/
theorem fine_center (d : ℕ) (hd : 4 ≤ d) {ε : ℝ} (he : 0 < ε) (hh : ε ≤ 1/2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], Fine n d (continuum d) ε := by
  let B := 3 * budget d / ε
  have hb : 0 ≤ B := div_nonneg (by linarith [budget_ge d]) he.le
  have hd' : 3 ≤ d := by omega
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hi : 0 < continuum d := lt_of_lt_of_le (by positivity) (continuum_floor d hd')
  obtain ⟨m,hm⟩ := eventually_wide d hd B
  refine ⟨max (d+2) m,?_⟩
  intro n hn inst
  have : NeZero d := ⟨by omega⟩
  have hs := hm n (by omega)
  have heq : ε*B = 3 * budget d := mul_div_cancel₀ _ he.ne'
  refine ⟨hi,he.le,hh,width_pos (by omega) (by omega),?_,?_⟩
  · rw [abs_mul,abs_of_pos (volume_pos n d)]
    refine (scaled_error hd' (by omega)).trans ?_
    rw [← heq]
    linarith [mul_le_mul_of_nonneg_left hs he.le,mul_nonneg he.le (sq_nonneg (n:ℝ))]
  · intro u h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pole_condition hb hs u h) he.le)
    linarith [budget_ge d]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
