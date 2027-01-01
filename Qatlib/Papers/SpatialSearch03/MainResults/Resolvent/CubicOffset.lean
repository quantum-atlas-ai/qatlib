/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.IncrementLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recovering the cubic finite-size coefficient from the dyadic increment

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- A bounded difference sequence whose dyadic defect has a limit is
determined by that limit. The argument controls all large integers. -/
theorem dyadic_contraction {f : ℕ → ℝ} {a B : ℝ}
    (hb : ∀ᶠ n in atTop, |f n| ≤ B)
    (ht : Tendsto (fun n => f n - f (2*n)/2) atTop (𝓝 (a/2))) :
    Tendsto f atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 <| hb.and <|
    Metric.tendsto_nhds.mp ht (ε/4) (by positivity)
  have hu (j : ℕ) : ∀ n ≥ N, |f n - a| ≤ ε/2 + (1/2:ℝ)^j * (B+|a|) := by
    induction j with
    | zero =>
      intro n hn
      rw [pow_zero,one_mul]
      exact (abs_sub _ _).trans (by linarith [(hN n hn).1])
    | succ j ih =>
      intro n hn
      have h := (hN n hn).2
      rw [Real.dist_eq,abs_lt] at h
      have hi := abs_le.mp (ih (2*n) (by omega))
      rw [pow_succ,abs_le]
      constructor <;> linarith [h.1,h.2,hi.1,hi.2]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_const (B+|a|)
  rw [zero_mul] at h
  obtain ⟨j,hj⟩ := (h.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))).exists
  have he' : (1/2:ℝ)^j * (B+|a|) < ε/2 := hj
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  exact (hu j n hn).trans_lt (by linarith)

/-- The first moment at positive side lengths, extended to zero to make
ordinary sequential limits convenient. -/
def finiteFirst (n d : ℕ) : ℝ :=
  if h : n ≠ 0 then @latSum1 n d ⟨h⟩ else 0

theorem finiteFirst_eq (n d : ℕ) [NeZero n] : finiteFirst n d = latSum1 n d := by
  rw [finiteFirst,dite_eq_left (NeZero.ne n)]

/-- The scaled finite-volume shift in the cubic lattice. -/
def cubicOffset (n : ℕ) : ℝ := n * (continuum 3 - finiteFirst n 3)

theorem cubicOffset_bound (hn : 5 ≤ n) : |cubicOffset n| ≤ 3 * budget 3 := by
  have : NeZero n := ⟨by omega⟩
  have h := first_moment_error (n:=n) (d:=3) (by decide) (by omega)
  rw [cubicOffset,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),finiteFirst_eq,abs_sub_comm]
  simpa using h

/-- A complete first-order asymptotic, stronger than the O(1/n) estimate
used in the detuning window. -/
theorem cubicOffset_limit : Tendsto cubicOffset atTop (𝓝 cubicCorrection) := by
  refine dyadic_contraction ((eventually_ge_atTop 5).mono fun _ h => cubicOffset_bound h) ?_
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact cubic_increment_limit.congr fun k => by
    simp only [cubicOffset,finiteFirst_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
