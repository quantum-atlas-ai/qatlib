/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RescaledBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common reciprocal kernel for the lattice sums and the secular equation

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

open scoped Classical
open Real

/-- The normalized inverse dispersion, extended by zero outside the centered
zone. This gives a fixed summation type as the side length varies. -/
def modeKernel (n : ℕ) (m : Frequency d) : ℝ :=
  if inZone n m then 4 * π^2 / scaledEnergy n m else 0

theorem modeKernel_zero (n d : ℕ) : modeKernel n (0 : Frequency d) = 0 := by
  simp [modeKernel,scaledEnergy_zero]

theorem modeKernel_centered [NeZero n] (v : V n d) :
    modeKernel n (centredVec n v) = 4 * π^2 / ((n:ℝ)^2 * energy v) := by
  rw [modeKernel,ite_eq_left (inZone_centered _),scaledEnergy_centered]

theorem modeKernel_bounds (hn : 0 < n) (m : Frequency d) :
    0 ≤ modeKernel n m ∧ modeKernel n m ≤ 4 * π^2 * (frequencySq m)⁻¹ := by
  by_cases hz : m = 0
  · simp [hz,modeKernel_zero,frequencySq_zero]
  have hp := zero_lt_one.trans_le (frequencySq_one hz)
  unfold modeKernel
  split
  · next hm =>
    have hl := (scaledEnergy_bounds hn hm).1
    have h : frequencySq m ≤ scaledEnergy n m := by linarith
    rw [div_eq_mul_inv]
    exact ⟨mul_nonneg (by positivity) (inv_nonneg.mpr (hp.le.trans h)),
      mul_le_mul_of_nonneg_left (inv_anti₀ hp h) (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem modeKernel_square (hn : 0 < n) (m : Frequency d) :
    modeKernel n m ^ 2 ≤ (4 * π^2)^2 * inverseFourth m := by
  have h := modeKernel_bounds hn m
  rw [inverseFourth,← mul_pow]
  exact pow_le_pow_left₀ h.1 h.2 _

theorem modeKernel_limit (m : Frequency d) :
    Tendsto (fun n : ℕ => modeKernel n m) atTop (𝓝 (frequencySq m)⁻¹) := by
  by_cases hz : m = 0
  · simp [hz,modeKernel_zero,frequencySq_zero]
  have hp := zero_lt_one.trans_le (frequencySq_one hz)
  have ht := (tendsto_const_nhds (x:=4 * π^2)).div (scaledEnergy_limit m) (by positivity)
  rw [show 4 * π^2 / (4 * π^2 * frequencySq m) = (frequencySq m)⁻¹ by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [inZone_eventually m] with n hn
  rw [modeKernel,ite_eq_left hn]
  rfl

/-- Exact reduction to the physical nonzero lattice modes for any summand
that vanishes at the origin. -/
theorem modeKernel_tsum (n d : ℕ) [NeZero n] (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑' m : Frequency d, f (modeKernel n m) =
      ∑ v ∈ rest n d, f (4*π^2 / ((n:ℝ)^2 * energy v)) := by
  have hh : Function.support (fun m : Frequency d => f (modeKernel n m)) ⊆
      Set.range (centredVec (d:=d) n) := by
    intro m hm
    rw [← inZone_iff]
    by_contra h
    apply hm
    change f (modeKernel n m) = 0
    rw [modeKernel,ite_eq_right h,hf]
  rw [← (centredVec_injective n).tsum_eq hh,tsum_fintype]
  simp_rw [modeKernel_centered]
  symm
  apply sum_subset (subset_univ _)
  intro m hm h
  have hz : m = 0 := by simpa [rest] using h
  simp [hz,hf]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
