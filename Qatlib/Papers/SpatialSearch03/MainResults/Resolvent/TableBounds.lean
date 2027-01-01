/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two natural-number inequalities for rounded lattice integrals

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- A two-sided interval after exact integer scaling. The difference
between the two correction terms is taken in the reals. -/
theorem table_interval {w k : ℕ} {v : ℝ} (hw : w = 0 ∨ w = 2) (hd : w+2 < d)
    (hs : HasSum (weightedReturn d w) ((2*(d:ℝ))^p*v)) (hk : 0 < k) :
    (tableCeiling d w k : ℝ) - (correctionCount d w k - (currentCount d w k : ℝ)) ≤
      tableDenominator d w p k * v ∧
      (tableDenominator d w p k : ℝ) * v ≤ tableCeiling d w k := by
  have : NeZero d := ⟨by omega⟩
  have he := return_bounds hw hd hs hk
  have ht : (tableCeiling d w k : ℝ) =
      (tailScale d : ℝ)*stepDenominator d k * returnUpper d w k := by
    rw [tableCeiling,Nat.cast_mul,upperCount_eq hd,mul_assoc]
  have hx : (tableDenominator d w p k : ℝ) * v =
      (tailScale d : ℝ)*stepDenominator d k * (dimensionGap d w * ((2*(d:ℝ))^p * v)) := by
    unfold tableDenominator dimensionGap
    push_cast [Nat.cast_sub hd.le]
    ring
  rw [ht,hx,correctionCount_eq (by omega) _ hk,← mul_sub]
  exact ⟨mul_le_mul_of_nonneg_left he.1 (by positivity),
    mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

/-- To check a rounded value a/b, compare the lower and upper certificates
to the open half-unit interval. All work in this test is integer arithmetic. -/
def tableTest (d w p k a b : ℕ) : Prop :=
  (2*a)*(tableDenominator d w p k) + 2*b*correctionCount d w k <
      2*b*(tableCeiling d w k + currentCount d w k) + tableDenominator d w p k ∧
  2*b*tableCeiling d w k < (2*a+1)*tableDenominator d w p k

instance tableTestDecidable (d w p k a b : ℕ) : Decidable (tableTest d w p k a b) := by
  unfold tableTest
  infer_instance

/-- Soundness of the rounding test for a return-series integral. -/
theorem tableTest_sound {w k a b : ℕ} {v : ℝ} (hw : w = 0 ∨ w = 2) (hd : w+2 < d)
    (hs : HasSum (weightedReturn d w) ((2*(d:ℝ))^p*v)) (hk : 0 < k) (hb : 0 < b)
    (test : tableTest d w p k a b) :
    |v - (a:ℝ)/b| < 1/(2*(b:ℝ)) := by
  obtain ⟨ha,hu⟩ := table_interval hw hd hs hk
  obtain ⟨hl,hr⟩ := test
  have hl' := Nat.cast_lt (α:=ℝ) |>.mpr hl
  have hr' := Nat.cast_lt (α:=ℝ) |>.mpr hr
  push_cast at hl' hr'
  have hc : 0 < (tableDenominator d w p k : ℝ) := Nat.cast_pos.mpr (tableDenominator_pos hd p k)
  have hm := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) b)
  have hn := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) b)
  have h : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [abs_lt]
  constructor
  · field_simp
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hl',hm]
  · field_simp
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hr',hn]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
