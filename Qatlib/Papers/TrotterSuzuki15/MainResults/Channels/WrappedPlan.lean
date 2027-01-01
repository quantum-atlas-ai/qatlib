/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.LocalPulse
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exactness at every Suzuki order for a sufficiently short segment
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Trajectory

/-- Interpret the two tags of the library Suzuki schedule
by the two wrapped physical summands, in their original order. -/
def instruction : Fock.Axis × ℝ → Gate Space
  | (.position,t) => physical 0 t
  | (.momentum,t) => physical 1 t

/-- Every instruction executes on the fixed full space using
one of the two given generators. -/
theorem instruction_legal (g : Fock.Axis × ℝ) : Legal (instruction g) := by
  rcases g with ⟨i,t⟩
  cases i
  · exact ⟨0,t,rfl⟩
  exact ⟨1,t,rfl⟩

/-- Products of appended lists act in right-to-left order. -/
theorem append_product (xs ys : List (Gate Space)) (z : Space) :
    product (xs ++ ys) z = product xs (product ys z) := by
  induction xs with
  | nil => rfl
  | cons G xs ih =>
    rw [List.cons_append,product,product,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply,ih]

/-- The actual short symmetric step is exact on the entire
orbit in a selected component. No gate is changed by the choice
of that component. -/
theorem short_step (ht : |t| ≤ width n/8) (s : ℝ) :
    physical 0 (t/2) (physical 1 t (physical 0 (t/2) (evolution s (state n)))) =
      evolution (t+s) (state n) := by
  rw [target_data.1.2.2.1,state,evolution,physical,physical,action_one,
    action_one,action_one,action_one,action_one,inputState,target_test]
  exact congrArg (channel n) (local_exact (pos n) (small n) (peak_windows _ _ s) ht)

/-- The recursive five-block composition is exact on this
orbit whenever the outer time step is small enough. Its
negative substeps obey the same bound. -/
theorem exact_plan (ht : |t| ≤ width n/8) (k : ℕ) (s : ℝ) :
    product ((Fock.plan k t).map instruction) (evolution s (state n)) =
      evolution (t+s) (state n) := by
  induction k generalizing t s with
  | zero =>
    change physical 0 (t/2) (physical 1 (t/2) (physical 1 (t/2)
      (physical 0 (t/2) (evolution s (state n))))) = _
    rw [← (realized 1).1.2.2.1,show t/2+t/2=t by ring,short_step ht]
  | succ k ih =>
    obtain ⟨hl,hr⟩ := recursiveSuzukiScale_bounds k
    have ha : |recursiveSuzukiScale k*t| ≤ width n/8 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr (by constructor <;> linarith))).trans ht
    have hb : |(1-4*recursiveSuzukiScale k)*t| ≤ width n/8 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr (by constructor <;> linarith))).trans ht
    simp only [Fock.plan,List.map_append,append_product,ih ha,ih hb]
    congr 2
    ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
