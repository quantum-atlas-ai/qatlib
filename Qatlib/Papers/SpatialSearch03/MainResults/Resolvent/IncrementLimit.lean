/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GapLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The scaled cubic first-moment increment has a finite limit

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
open scoped Classical

/-- Separate the single origin from the summable inverse fourth powers. -/
def gridMajorant (m : Frequency d) : ℝ :=
  (Fintype.card (HalfPair d) : ℝ) *
    ((if m = 0 then 1 else 0) + (d*π^2 + (5*d*π^2)^2) * inverseFourth m)

theorem gridMajorant_summable (hd : d ≤ 3) :
    Summable (gridMajorant (d:=d)) := by
  have h : Summable (fun m : Frequency d => if m = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s:={0}) fun m hm => by simpa using hm
  exact (h.add ((inverseFourth_summable hd).mul_left _)).mul_left _

theorem gridGap_bound (hn : 2 ≤ n) (m : Frequency d) :
    ‖gridGap n m‖ ≤ gridMajorant m := by
  rw [gridGap,gridMajorant]
  split
  · next hm =>
    refine (norm_sum_le _ _).trans ?_
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p _ => ?_
    rw [Real.norm_eq_abs]
    by_cases h : m = 0
    · subst m
      simpa [inverseFourth_zero] using pairedGap_origin hn p
    · simpa [h] using pairedGap_bound hn hm h p
  · rw [norm_zero]
    have hi := inverseFourth_nonneg m
    split <;> positivity

theorem gridLimit_summable (hd : d ≤ 3) : Summable (gridLimit (d:=d)) := by
  refine Summable.of_norm_bounded (gridMajorant_summable hd) fun m => ?_
  exact le_of_tendsto (gridGap_limit m).norm
    ((eventually_ge_atTop 2).mono fun _ hn => gridGap_bound hn m)

/-- The explicit series for the cubic coefficient of I₁,₃ − S₁,₃(n). -/
def cubicCorrection : ℝ := (∑' m : Frequency 3, gridLimit m) / 32

/-- The dyadic increment is asymptotic at scale 1/n. No differentiability
of the singular continuum integral is used. -/
theorem cubic_increment_limit :
    Tendsto (fun k : ℕ => (k+1:ℝ) * (latSum1 (2*(k+1)) 3 - latSum1 (k+1) 3))
      atTop (𝓝 (cubicCorrection / 2)) := by
  have ht : Tendsto (fun n : ℕ => ∑' m : Frequency 3, gridGap n m) atTop
      (𝓝 (∑' m : Frequency 3, gridLimit m)) :=
    tendsto_tsum_of_dominated_convergence (gridMajorant_summable (by decide : 3 ≤ (3:ℕ)))
      gridGap_limit ((eventually_ge_atTop 2).mono fun _ hn => gridGap_bound hn)
  have hu := (ht.comp (tendsto_add_atTop_nat 1)).div_const 64
  rw [show cubicCorrection/2 = (∑' m : Frequency 3, gridLimit m)/64 by
    unfold cubicCorrection;ring]
  exact hu.congr fun k => by
    simp only [Function.comp_apply,gridGap_identity,Nat.cast_add,Nat.cast_one]
    ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
