/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FoldedEnergy
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Scalar dispersion and Fourier sums on one periodic axis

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
variable [NeZero n]

/-- The one-dimensional summand of the Laplacian spectrum. -/
def cycleEnergy (j : ZMod n) := 2*(1 - (ZMod.stdAddChar j).re)

theorem cycleEnergy_zero (n : ℕ) [NeZero n] : cycleEnergy (0 : ZMod n) = 0 := by
  simp [cycleEnergy,AddChar.map_zero_eq_one]

theorem cycleEnergy_cast (j : ZMod n) :
    (cycleEnergy j : ℂ) = 2 - ZMod.stdAddChar j - conj (ZMod.stdAddChar j) := by
  rw [cycleEnergy,sub_sub,Complex.add_conj]
  push_cast
  ring

theorem cycle_character_unit (j : ZMod n) :
    ZMod.stdAddChar j * conj (ZMod.stdAddChar j) = 1 := by
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,add_neg_cancel,
    AddChar.map_zero_eq_one]

theorem cycle_character_pow (j : ZMod n) (k : ℕ) :
    ZMod.stdAddChar j ^ k = ZMod.stdAddChar (j * (k : ZMod n)) := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]

theorem cycle_character_period (j : ZMod n) :
    ZMod.stdAddChar j ^ n = 1 := by
  rw [cycle_character_pow,ZMod.natCast_self,mul_zero,AddChar.map_zero_eq_one]

theorem cycle_character_ne {j : ZMod n} (hj : j ≠ 0) : ZMod.stdAddChar j ≠ 1 := by
  rw [← (ZMod.stdAddChar (N:=n)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne hj

theorem cycle_character_sum {k : ℕ} (hk : k < n) :
    ∑ j : ZMod n, ZMod.stdAddChar j ^ k = if k = 0 then (n:ℂ) else 0 := by
  simp_rw [cycle_character_pow]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff]
  by_cases he : k = 0
  · simp [he]
  · have hn : ¬ n ∣ k := fun h => hk.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero he) h)
    simp [hn,he]

theorem cycleEnergy_sin (j : ZMod n) :
    cycleEnergy j = 4 * Real.sin (π*(j.val:ℝ)/n)^2 := by
  have he : ZMod.stdAddChar j =
      Complex.exp (((2*(π*j.val/n) : ℝ) : ℂ)*Complex.I) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    push_cast
    congr 1
    ring
  rw [cycleEnergy,he,Complex.exp_ofReal_mul_I_re,cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (π*(j.val:ℝ)/n)]

theorem spectrum_split (v : V n d) : energy v = ∑ i, cycleEnergy (v i) := by
  rw [energy,← band_point,band,mul_sum]
  exact sum_congr rfl fun _ _ => rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
