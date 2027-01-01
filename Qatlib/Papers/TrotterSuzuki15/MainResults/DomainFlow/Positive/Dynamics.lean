/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Jets
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two physical groups and their differentiated multiplication operators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- Each field times i generates an actual multiplication group. -/
def waves (n : ℕ) : Flow Packet :=
  potentialFlow (field n) (field_data n).1 (field_data n).2

/-- The second summand is inverse translation conjugated by the
perturbed phase. -/
def reversePulse : Flow Packet := reverseDrift perturbed smooth

/-- The actual input list has two allowed summands. -/
def terms := [drift,reversePulse]

/-- The zeroth field generates the exact sum. -/
theorem sum_gen : (waves 0).gen = drift.gen + reversePulse.gen := by
  change (waves 0).gen = diff + ((waves 0).gen - diff)
  abel

/-- The generator equation with the same ordered list as in (3). -/
theorem exact_sum : (waves 0).gen = (terms.map Flow.gen).sum := by
  simp [terms,sum_gen]

/-- Every two multiplication directions commute. -/
theorem commute (m n : ℕ) : ad (waves m).gen (waves n).gen = 0 := by
  ext f x
  change ((waves m).gen ((waves n).gen f) - (waves n).gen ((waves m).gen f)) x = 0
  rw [sub_eval]
  exact sub_eq_zero.mpr (mul_left_comm ((field m x : ℂ)*Complex.I)
    ((field n x : ℂ)*Complex.I) (f x))

/-- Translation takes a bracket into the next derivative field. -/
theorem advance (n : ℕ) : ad drift.gen (waves n).gen = (waves (n+1)).gen := by
  refine (diff_potential (field n) (field_data n).1).trans ?_
  apply LinearMap.ext
  intro f
  apply Packet.ext
  intro x
  change _ = (field (n+1) x : ℂ)*Complex.I*f x
  rw [step,potential_eval]

/-- A bracket of opposite active terms produces the first derivative. -/
theorem cross : ad drift.gen reversePulse.gen = (waves 1).gen := by
  have h := advance 0
  rwa [sum_gen,map_add,ad_self,zero_add] at h

/-- Brackets with the reverse summand give the opposite derivative. -/
theorem retreat (n : ℕ) :
    ad reversePulse.gen (waves n).gen = -(waves (n+1)).gen := by
  have hh := commute 0 n
  have he : ad (drift.gen + reversePulse.gen) (waves n).gen =
      ad drift.gen (waves n).gen + ad reversePulse.gen (waves n).gen := by
    simp only [ad,LinearMap.coe_mk,AddHom.coe_mk,add_mul,mul_add]
    abel
  rw [sum_gen,he,advance] at hh
  exact eq_neg_of_add_eq_zero_right hh

/-- The potential represented by a multiplication direction at
any spatial point. -/
theorem waves_eval (n : ℕ) (v : Packet) (x : ℝ) :
    (waves n).gen v x = (field n x : ℂ)*Complex.I*v x := rfl

/-- The exact full trajectory consists of real-time unit phases
on the same input. -/
theorem motion (t : ℝ) (v : Packet) (x : ℝ) :
    (waves 0).act t v x = Complex.exp (((t*field 0 x:ℝ):ℂ)*Complex.I)*v x := rfl

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
