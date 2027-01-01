/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Frequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Haar and lattice averages coincide below the aliasing threshold

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

theorem separates [NeZero n] {m : Fin d → ℤ} (h : ∀ i, (m i).natAbs < n) (hm : m ≠ 0) :
    ∃ z : Torus d, mon m z ≠ 1 := by
  have he := reduceFreq_ne h hm
  obtain ⟨j,hj⟩ : ∃ j, reduceFreq n m j ≠ 0 := by
    by_contra! h'
    exact he (funext h')
  refine ⟨point (step n j),?_⟩
  rw [mon_point,wave_step,← (ZMod.stdAddChar (N := n)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne hj

theorem zero_average [NeZero n] {m : Fin d → ℤ} (h : ∀ i, (m i).natAbs < n) (hm : m ≠ 0) :
    ∫ z, mon m z ∂angular d = 0 := by
  obtain ⟨u,hu⟩ := separates h hm
  have hv := integral_mul_left_eq_self (μ := angular d) (mon m) u
  simp_rw [mon_mul] at hv
  rw [integral_const_mul] at hv
  exact (mul_eq_zero.mp (show (mon m u - 1) * (∫ z, mon m z ∂angular d) = 0 by
    rw [sub_mul,hv,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem mon_exact [NeZero n] {m : Fin d → ℤ} (h : ∀ i, (m i).natAbs < n) :
    grid n (mon m) = ∫ z, mon m z ∂angular d := by
  by_cases hm : m = 0
  · subst m
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp [grid,hn]
  · rw [zero_average h hm,grid]
    simp_rw [mon_point]
    rw [wave_sum,ite_eq_right (reduceFreq_ne h hm),mul_zero]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
