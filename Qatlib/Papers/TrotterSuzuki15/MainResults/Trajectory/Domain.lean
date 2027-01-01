/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Canonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An invariant number domain for the unbounded polynomial algebra
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Finite linear combinations of number vectors, a common invariant
domain for all polynomials in the canonical coordinates. -/
def core : Submodule ℂ State where
  carrier := {v | ∃ m, Low m v}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨m,hv⟩ ⟨n,hw⟩
    refine ⟨m+n,fun i hi => ?_⟩
    change v i + w i = 0
    rw [hv _ (by omega),hw _ (by omega),add_zero]
  smul_mem' := by
    rintro a v ⟨m,hv⟩
    refine ⟨m,fun i hi => ?_⟩
    change a • v i = 0
    rw [hv _ hi,smul_zero]

/-- Algebraic endomorphisms of the common domain. -/
abbrev End := Module.End ℂ core

/-- One support bound for a vector in the polynomial domain. -/
def level (v : core) : ℕ := Classical.choose v.property

/-- The selected bound indeed contains every occupied level. -/
theorem low_level (v : core) : Low (level v) (v : State) :=
  Classical.choose_spec v.property

variable {b : ℕ} {X : Family}

/-- The action of a local family on the polynomial domain is
defined by its stabilized finite value. -/
def Local.act (h : Local b X) (v : core) : core :=
  ⟨lift (X (level v+b)) v,level v+b,h.low (low_level v) le_rfl⟩

/-- Every larger cutoff gives exactly the same domain vector. -/
theorem Local.act_eq (h : Local b X) (v : core) {D : ℕ} (hd : level v+b ≤ D) :
    (h.act v : State) = lift (X D) v :=
  h.eq (low_level v) le_rfl hd

/-- The possibly unbounded operator acts linearly and preserves
the common domain, with no top truncation in the resulting algebra. -/
def Local.operator (h : Local b X) : End where
  toFun := h.act
  map_add' v w := by
    let D := level (v+w) + level v + level w + b
    apply Subtype.ext
    change (h.act (v+w) : State) = (h.act v : State) + (h.act w : State)
    rw [h.act_eq _ (D := D) (by unfold D; omega),
      h.act_eq v (D := D) (by unfold D; omega),h.act_eq w (D := D) (by unfold D; omega)]
    exact map_add _ _ _
  map_smul' a v := by
    let D := level (a • v) + level v + b
    apply Subtype.ext
    change (h.act (a • v) : State) = a • (h.act v : State)
    rw [h.act_eq _ (D := D) (by unfold D; omega),h.act_eq v (D := D) (by unfold D; omega)]
    exact map_smul _ _ _

/-- The operator agrees with every cutoff containing its actual
input support and the specified number of additional levels. -/
theorem Local.operator_eq (h : Local b X) (v : core) {m D : ℕ}
    (hv : Low m (v : State)) (hd : m+b ≤ D) :
    (h.operator v : State) = lift (X D) v := by
  have he : (h.operator v : State) = lift (X (level v+b+D)) v :=
    h.act_eq v (by omega)
  exact he.trans (h.eq hv (by omega) hd)

/-- Images in the invariant domain obey the predicted support rule. -/
theorem Local.operator_low (h : Local b X) (v : core) {m : ℕ} (hv : Low m (v : State)) :
    Low (m+b) (h.operator v : State) := by
  rw [h.operator_eq v hv le_rfl]
  exact h.low hv le_rfl

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
