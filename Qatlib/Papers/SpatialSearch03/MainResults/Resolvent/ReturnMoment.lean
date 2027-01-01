/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AxisEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Integer return counts for the angular moments

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Number of walks returning to the origin after 2k steps in d dimensions.
Choose the positions and directions of the steps on the new axis. -/
def returnWays : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | d+1, k => ∑ j ∈ range (k+1), (2*k).choose (2*j) * j.centralBinom * returnWays d (k-j)

/-- A sum of length 2k+1 with zero odd terms reduces to k+1 even terms. -/
theorem even_sum (k : ℕ) (f : ℕ → ℝ) (h : ∀ j, f (2*j+1) = 0) :
    ∑ i ∈ range (2*k+1), f i = ∑ j ∈ range (k+1), f (2*j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,sum_range_succ,sum_range_succ,h,add_zero,ih,
      sum_range_succ (fun j => f (2*j)) (k+1),show 2*(k+1)=2*k+1+1 by omega]

/-- Expanding the last axis of a powered cosine sum inside the Haar integral. -/
theorem axisSum_insert {i : Fin d} {S : Finset (Fin d)} (hi : i ∉ S) (k : ℕ) :
    (∫ z, axisSum (insert i S) z ^ (2*k) ∂angular d) =
      ∑ j ∈ range (k+1), ((2*k).choose (2*j) : ℝ) * j.centralBinom *
        ∫ z, axisSum S z ^ (2*(k-j)) ∂angular d := by
  let F (j : ℕ) (z : Torus d) := cosinePair i z ^ j * axisSum S z ^ (2*k-j) *
      ((2*k).choose j : ℝ)
  have hf (j : ℕ) : Integrable (F j) (angular d) :=
    angular_integrable (((cosinePair_continuous i).pow _).mul
      ((axisSum_continuous S).pow _ ) |>.mul continuous_const)
  have he (z : Torus d) : axisSum (insert i S) z ^ (2*k) =
      ∑ j ∈ range (2*k+1), F j z := by
    rw [axisSum,sum_insert hi,add_pow]
    rfl
  have hx (j : ℕ) : (∫ z, F j z ∂angular d) =
      axisMean i (fun z => axisSum S z ^ (2*k-j)) j * ((2*k).choose j : ℝ) :=
    integral_mul_const _ _
  have hc (a : ℕ) : Continuous (fun z => axisSum S z ^ a) := (axisSum_continuous S).pow _
  have hs (a : ℕ) (z : Torus d) (t : ℝ) :
      axisSum S (turn i t * z) ^ a = axisSum S z ^ a := by rw [axisSum_fixed hi]
  have ho (j : ℕ) : (∫ z, F (2*j+1) z ∂angular d) = 0 := by
    rw [hx,axisMean_odd (hc _) (hs _),
      zero_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hf j),even_sum k _ ho]
  refine sum_congr rfl fun j _ => ?_
  rw [hx,axisMean_even (hc _) (hs _),
    Nat.mul_sub]
  ring

/-- The even angular moments of an unnormalized lattice symbol are the
integer return counts. -/
theorem returnWays_integral (S : Finset (Fin d)) (k : ℕ) :
    (∫ z, axisSum S z ^ (2*k) ∂angular d) = (returnWays S.card k : ℝ) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    by_cases h : k = 0
    · simp [h,axisSum,returnWays]
    · simp [axisSum,returnWays,h,zero_pow (by positivity : 2*k ≠ 0)]
  | @insert i S hi ih =>
    rw [axisSum_insert hi,card_insert_of_notMem hi,returnWays]
    simp_rw [ih]
    push_cast
    rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
