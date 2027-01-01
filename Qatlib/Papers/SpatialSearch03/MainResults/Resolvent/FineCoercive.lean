/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.DoublingGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform lower bounds at both displacements, including wrapped modes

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

/-- A fine coordinate still has at least the original integer magnitude after
folding at the endpoints of the doubled grid. -/
theorem doubled_coordinate (hn : 2 ≤ n) {u v b k : ℤ}
    (hu : u*2 ∈ Set.Ioc (-(n:ℤ)) n) (hb : |b| ≤ 1)
    (h : 2*u + b = v + 2*((n:ℤ)*k)) : |u| ≤ |v| := by
  obtain ⟨h1,h2⟩ := hu
  rw [abs_le] at hb
  have hp : 0 ≤ (n:ℤ) := by positivity
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have ht := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hp
    rw [mul_neg_one] at ht
    omega
  · rw [hk,mul_zero] at h
    omega
  · have ht := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hp
    rw [mul_one] at ht
    omega

theorem fineIndex_radius (hn : 2 ≤ n) {m : Frequency d} (hm : inZone n m) (p : HalfPair d) :
    frequencySq m ≤ frequencySq (centredVec (2*n) (reduceMode (2*n) (fineIndex m p))) := by
  refine sum_le_sum fun i _ => ?_
  obtain ⟨k,h⟩ := centered_shift (2*n) (fineIndex m p) i
  push_cast at h
  rw [mul_assoc] at h
  have he := doubled_coordinate hn (hm i) (halfStep_le p i) (k:=k)
    (v:=centredVec (2*n) (reduceMode (2*n) (fineIndex m p)) i) h
  have hi : |(m i:ℝ)| ≤
      |(centredVec (2*n) (reduceMode (2*n) (fineIndex m p)) i:ℝ)| := by exact_mod_cast he
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

/-- Both fine energies in the paired average dominate the squared radius. -/
theorem fineEnergy_lower (hn : 2 ≤ n) {m : Frequency d} (hm : inZone n m) (p : HalfPair d) :
    4 * frequencySq m ≤ fineEnergy n m p := by
  have hp : 0 < n := by omega
  have : NeZero n := ⟨hp.ne'⟩
  have he := (scaledEnergy_bounds (show 0 < 2*n by omega)
    (inZone_centered (reduceMode (2*n) (fineIndex m p)))).1
  rw [scaledEnergy_fold] at he
  unfold fineEnergy
  linarith [fineIndex_radius hn hm p]

/-- The fine radius is nonzero for every nonzero coarse index,
independently of any side length. -/
theorem fineIndex_nonzero {m : Frequency d} (hm : m ≠ 0) (p : HalfPair d) :
    fineIndex m p ≠ 0 := by
  intro h
  apply hm
  funext i
  have hi := congrFun h i
  change 2*m i + halfStep p i = 0 at hi
  have hb := abs_le.mp (halfStep_le p i)
  change m i = 0
  omega

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
