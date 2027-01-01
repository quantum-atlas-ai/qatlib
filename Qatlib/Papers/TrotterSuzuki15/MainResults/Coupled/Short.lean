/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong solutions on the short time interval
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- A solution path on the fixed short interval, required to
start at the identity. All strong derivatives are computed on D. -/
def Short (W : ℝ → Gate D) (Y : Operator D) :=
  W 0 = 1 ∧ ∀ t : ℝ, |t| ≤ 1/2 → Along W t Y

variable {X Y : Operator D}

/-- Two independent sector paths together solve the sum equation.
Only commutation with the second generator is needed. -/
theorem Short.mul {W V : ℝ → Gate D} (hw : Short W X) (hv : Short V Y)
    (h : ∀ t v, W t (Y v) = Y (W t v)) : Short (fun t => W t * V t) (X+Y) := by
  refine ⟨by simp only [hw.1,hv.1,one_mul],fun t ht => ?_⟩
  exact (hw.2 t ht).mul (hv.2 t ht) (h t)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
