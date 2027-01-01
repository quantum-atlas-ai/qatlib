/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GapBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Pointwise limit of a symmetrized refinement step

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

/-- Euclidean version of the paired reciprocal difference, before the
common factor 1/(4π²) is applied. -/
def pairedLimit (m : Frequency d) (p : HalfPair d) : ℝ :=
  (4 * (frequencySq (fineIndex m p))⁻¹ +
    4 * (frequencySq (fineIndex m p.swap))⁻¹) / 2 - (frequencySq m)⁻¹

def gridLimit (m : Frequency d) : ℝ :=
  (∑ p : HalfPair d, pairedLimit m p) / (4*π^2)

/-- Taking reciprocals at the origin is harmless because that mode is absent
in the original sums and its summand is identically zero. -/
theorem inverse_energy_limit (m : Frequency d) :
    Tendsto (fun n : ℕ => (scaledEnergy n m)⁻¹) atTop
      (𝓝 ((frequencySq m)⁻¹ / (4*π^2))) := by
  by_cases h : m = 0
  · simp [h,scaledEnergy_zero,frequencySq_zero]
  have hp := zero_lt_one.trans_le (frequencySq_one h)
  have ht := (scaledEnergy_limit m).inv₀ (by positivity)
  rwa [mul_inv,mul_comm,← div_eq_mul_inv] at ht

theorem inverse_fine_limit (m : Frequency d) (p : HalfPair d) :
    Tendsto (fun n : ℕ => (fineEnergy n m p)⁻¹) atTop
      (𝓝 (4 * ((frequencySq (fineIndex m p))⁻¹ / (4*π^2)))) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n => n) (fun n => by omega) tendsto_id
  have ht := ((inverse_energy_limit (fineIndex m p)).comp h2).const_mul 4
  exact ht.congr fun n => by simp [Function.comp,fineEnergy,div_eq_mul_inv,mul_comm]

theorem pairedGap_limit (m : Frequency d) (p : HalfPair d) :
    Tendsto (fun n : ℕ => pairedGap n m p) atTop (𝓝 (pairedLimit m p / (4*π^2))) := by
  have ht := (((inverse_fine_limit m p).add (inverse_fine_limit m p.swap)).div_const 2).sub
    (inverse_energy_limit m)
  convert ht using 2
  · rfl
  unfold pairedLimit
  ring

theorem gridGap_limit (m : Frequency d) :
    Tendsto (fun n : ℕ => gridGap n m) atTop (𝓝 (gridLimit m)) := by
  rw [gridLimit,sum_div]
  have ht := tendsto_finsetSum (f:=fun p n => pairedGap n m p) univ
    (fun p _ => pairedGap_limit m p)
  refine ht.congr' ?_
  filter_upwards [inZone_eventually m] with n hn
  rw [gridGap,ite_eq_left hn]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
