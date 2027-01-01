/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact left generator for a product of unbounded flows
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Chronological product in matrix order. The rightmost action
is applied to the input first. -/
def run : List (Flow D) → ℝ → Gate D
  | [], _ => LinearIsometryEquiv.refl ℂ D
  | g::xs, t => (run xs t).trans (g.act t)

/-- The product of two lists acts by composition in matrix order. -/
theorem run_append (xs ys : List (Flow D)) (u : ℝ) (v : D) :
    run (xs ++ ys) u v = run xs u (run ys u v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,LinearIsometryEquiv.trans_apply,ih]

/-- Zero time is exact for every product. -/
theorem run_zero (xs : List (Flow D)) (v : D) : run xs 0 v = v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [run,LinearIsometryEquiv.trans_apply,ih,x.zero]

/-- The inverse of a product first undoes the leftmost factor. -/
theorem inverse_cons (g : Flow D) (xs : List (Flow D)) (t : ℝ) (v : D) :
    (run (g::xs) t).symm v = (run xs t).symm (g.act (-t) v) := by
  apply (run (g::xs) t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,run,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,← g.add,add_neg_cancel,g.zero]

/-- The conjugation operation by a single unitary pulse, linear in
the input endomorphism even when it is unbounded. -/
def conjugate (g : Flow D) (u : ℝ) : Module.End ℝ (Operator D) where
  toFun Y := (g.act u).toLinearEquiv.toLinearMap * Y * (g.act (-u)).toLinearEquiv.toLinearMap
  map_add' := by intro Y Z; simp only [mul_add,add_mul]
  map_smul' := by intro c Y; simp

/-- A single conjugation is measured on the inversely displaced input. -/
theorem conjugate_apply (g : Flow D) (u : ℝ) (Y : Operator D) (v : D) :
    conjugate g u Y v = g.act u (Y (g.act (-u) v)) := rfl

/-- Conjugation by every letter of a prefix. -/
def transport : List (Flow D) → ℝ → Operator D → Operator D
  | [], _, Y => Y
  | g::xs, u, Y => conjugate g u (transport xs u Y)

/-- The recursive left generator of a whole physical product. -/
def left : List (Flow D) → ℝ → Operator D
  | [], _ => 0
  | g::xs, u => g.gen + conjugate g u (left xs u)

/-- The left generator is the sum of the individual generators
transported by the corresponding prefixes. -/
theorem left_sum (xs : List (Flow D)) (u : ℝ) :
    left xs u = ∑ j ∈ Finset.range xs.length,
      transport (xs.take j) u ((xs.map Flow.gen).getD j 0) := by
  induction xs with
  | nil => simp [left]
  | cons g xs ih =>
    rw [left,ih,map_sum,List.length_cons,Finset.sum_range_succ',add_comm]
    rfl

/-- Variation of the inverse product acting on any moving input.
All unbounded generators in the defect act on the unperturbed state. -/
theorem inverse_derivative (xs : List (Flow D)) {f : ℝ → D} {t : ℝ} {w : D}
    (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (run xs u).symm (f u))
      ((run xs t).symm (w - left xs t (f t))) t := by
  induction xs generalizing f w with
  | nil => simpa only [left,LinearMap.zero_apply,sub_zero] using! h
  | cons g xs ih =>
    simp only [inverse_cons,left,LinearMap.add_apply,conjugate_apply,← sub_sub,
      map_sub,g.cancel]
    simpa only [map_sub] using ih (g.inverse_moving h)

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
