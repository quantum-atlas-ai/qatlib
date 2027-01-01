/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.NumberSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matrix actions in a fixed infinite-dimensional number space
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


/-- One cutoff matrix in number coordinates. -/
abbrev Op (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

/-- A sequence of cutoff matrices with varying dimension. -/
abbrev Family := (D : ℕ) → Op D

/-- Compare matrices of different dimensions on a fixed Hilbert
space by compressing the input and zero-extending the output. -/
def lift {D : ℕ} (A : Op D) : State →ₗ[ℂ] State :=
  (pad D).comp (((Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin D)) A).toLinearMap.comp (cut D))

variable {D : ℕ}

/-- Evaluation of the lifted action in the original finite state space. -/
theorem lift_eq (A : Op D) (v : State) :
    lift A v = pad D (onState (cut D v) A) := rfl

/-- The lifted identity is the orthogonal projection onto the first D levels. -/
theorem lift_one (v : State) : lift (1 : Op D) v = pad D (cut D v) := by
  rw [lift_eq,onState_one]

/-- Cutting back recovers the precise finite matrix action. -/
theorem cut_lift (A : Op D) (v : State) : cut D (lift A v) = onState (cut D v) A := by
  rw [lift_eq,cut_pad]

/-- Matrix multiplication is preserved on the common space. -/
theorem lift_mul (A B : Op D) (v : State) : lift (A*B) v = lift A (lift B v) := by
  rw [lift_eq,onState_mul,lift_eq A,cut_lift]

/-- Lifting is additive in the operator argument. -/
theorem lift_add (A B : Op D) (v : State) : lift (A+B) v = lift A v + lift B v := by
  simp only [lift_eq,map_add]

/-- Lifting preserves the difference of two operators. -/
theorem lift_sub (A B : Op D) (v : State) : lift (A-B) v = lift A v - lift B v := by
  simp only [lift_eq,map_sub]

/-- Lifting preserves complex scalar multiplication in the matrix. -/
theorem lift_smul (a : ℂ) (A : Op D) (v : State) : lift (a • A) v = a • lift A v := by
  simp only [lift_eq,onState_eq,map_smul,_root_.smul_apply]

/-- The length of the lifted output equals that of the finite output. -/
theorem norm_lift (A : Op D) (v : State) : ‖lift A v‖ = ‖onState (cut D v) A‖ := by
  rw [lift_eq,norm_pad]

/-- A cutoff unitary acts contractively after extension. -/
theorem lift_contract {U : Op D} (hu : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (v : State) :
    ‖lift U v‖ ≤ ‖v‖ := by
  rw [norm_lift]
  exact (contract _ hu).trans (norm_cut D v)

/-- Each cutoff unitary has Lipschitz constant one on the common space. -/
theorem lift_dist {U : Op D} (hu : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (v w : State) :
    dist (lift U v) (lift U w) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact lift_contract hu _

/-- A finite unitary preserves the norm of every retained input. -/
theorem norm_lift_unitary {U : Op D} (hu : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (v : State) : ‖lift U v‖ = ‖cut D v‖ := by
  rw [norm_lift]
  refine le_antisymm (contract _ hu) ?_
  have hs : star U ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,star_star]
    exact hu.1
  have h := contract (onState (cut D v) U) hs
  rw [← onState_mul,hu.1,onState_one] at h
  exact h

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
