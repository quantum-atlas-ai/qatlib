/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Dispersion at arbitrary integer frequencies modulo the lattice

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

/-- Reduction modulo the lattice in every coordinate. -/
def reduceMode (n : ℕ) (m : Frequency d) : V n d := fun i => (m i : ZMod n)

/-- The representative change is an integer multiple of the side length. -/
theorem centered_shift (n : ℕ) (m : Frequency d) (i : Fin d) :
    ∃ k : ℤ, m i = centredVec n (reduceMode n m) i + n*k := by
  have he : ((centredVec n (reduceMode n m) i : ℤ) : ZMod n) = (m i : ZMod n) :=
    ZMod.coe_valMinAbs _
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact ⟨k,by omega⟩

theorem scaledEnergy_angle (n : ℕ) (m : Frequency d) :
    scaledEnergy n m = (n:ℝ)^2 * (2 * ∑ i, (1 - cos (2*π*(m i:ℝ)/n))) := by
  unfold scaledEnergy band
  congr 2
  apply sum_congr rfl
  intro i _
  rw [angles,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,mul_div_assoc]
  rfl

/-- Periodicity allows the angle to leave the centered cube. -/
theorem scaledEnergy_reduce (n : ℕ) [NeZero n] (m : Frequency d) :
    scaledEnergy n m = (n:ℝ)^2 * energy (reduceMode n m) := by
  rw [scaledEnergy_angle,energy,dispersion]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨k,hk⟩ := centered_shift n m i
  have hn := NeZero.pos n
  have he : (m i : ℝ) = (centredVec n (reduceMode n m) i : ℝ) + n*(k:ℝ) := by
    exact_mod_cast hk
  have hh : 2*π*(m i:ℝ)/n =
      waveVector n (reduceMode n m) i + (k:ℝ)*(2*π) := by
    rw [he]
    unfold waveVector centredVec
    field_simp
  rw [hh,Real.cos_add_int_mul_two_pi]

theorem scaledEnergy_fold (n : ℕ) [NeZero n] (m : Frequency d) :
    scaledEnergy n (centredVec n (reduceMode n m)) = scaledEnergy n m := by
  rw [scaledEnergy_centered,scaledEnergy_reduce n m]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
