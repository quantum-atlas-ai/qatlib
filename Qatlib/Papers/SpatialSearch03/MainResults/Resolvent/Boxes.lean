/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Coordinates
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nested positive-coordinate boxes on the finite torus

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {r : ℕ}

/-- A small one-sided box, with width measured in integer lattice units. -/
def positiveBox (n d r : ℕ) : Finset (V n d) :=
  univ.image (fun a : Fin d → Fin r => fun j => ((a j).val : ZMod n))

omit [NeZero n] in
theorem box_val (hr : r ≤ n) {m : V n d} (hm : m ∈ positiveBox n d r) (i : Fin d) :
    (m i).val < r := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hm
  rw [ZMod.val_natCast_of_lt ((a i).isLt.trans_le hr)]
  exact (a i).isLt

omit [NeZero n] in
theorem positiveBox_card (d : ℕ) (hr : r ≤ n) :
    (positiveBox n d r).card = r^d := by
  have hin : Function.Injective (fun a : Fin d → Fin r => fun j => ((a j).val : ZMod n)) := by
    intro a b h
    funext i
    apply Fin.ext
    have e := congrArg ZMod.val (congrFun h i)
    simpa only [ZMod.val_natCast_of_lt ((a i).isLt.trans_le hr),
      ZMod.val_natCast_of_lt ((b i).isLt.trans_le hr)] using e
  rw [positiveBox,card_image_of_injective _ hin]
  simp

theorem val_coord (m : V n d) (i : Fin d) : coordNat n m i ≤ (m i).val := by
  by_cases h : (m i).val ≤ n / 2
  · rw [coordNat,ZMod.valMinAbs_def_pos,ite_eq_left h,Int.natAbs_natCast]
  · exact (ZMod.natAbs_valMinAbs_le _).trans (le_of_not_ge h)

theorem box_energy (hr : r ≤ n) {m : V n d} (hm : m ∈ positiveBox n d r) :
    energy m ≤ (d : ℝ) * (4 * Real.pi ^ 2 / (n : ℝ)^2 * ((r-1 : ℕ) : ℝ)^2) := by
  apply (dispersion_le_sum_sq _).trans
  have h : ∀ i : Fin d, coordNat n m i ≤ r-1 := fun i =>
    Nat.le_sub_one_of_lt ((val_coord m i).trans_lt (box_val hr hm i))
  refine le_trans (b := ∑ _i : Fin d, 4 * Real.pi ^ 2 / (n : ℝ)^2 * ((r-1 : ℕ) : ℝ)^2) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [waveVector_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (h i) : (coordNat n m i : ℝ) ≤ ((r-1 : ℕ) : ℝ)) 2) (by positivity)
  · simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
