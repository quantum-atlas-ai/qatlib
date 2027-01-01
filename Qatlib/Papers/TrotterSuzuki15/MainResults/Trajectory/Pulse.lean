/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The limiting kinetic and potential pulses are genuine unitaries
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


/-- Value of the strong limit trajectory of the selected direction. -/
def Axis.flow (a : Axis) (t : ℝ) (v : State) : State :=
  Classical.choose (a.strong_limit t v)

/-- Characterization of the trajectory by the cutoff exponentials. -/
theorem Axis.flow_limit (a : Axis) (t : ℝ) (v : State) :
    Tendsto (fun D => lift (a.block t D) v) atTop (𝓝 (a.flow t v)) :=
  Classical.choose_spec (a.strong_limit t v)

/-- Norm preservation on the entire Hilbert space follows from
the exact finite unitary and strong convergence of its input projection. -/
theorem Axis.flow_norm (a : Axis) (t : ℝ) (v : State) : ‖a.flow t v‖ = ‖v‖ := by
  refine tendsto_nhds_unique (a.flow_limit t v).norm ?_
  simp only [norm_lift_unitary (a.block_unitary _ _)]
  simpa only [norm_pad] using (pad_cut_limit v).norm

/-- Zero physical time gives the identity on the full space. -/
theorem Axis.flow_zero (a : Axis) (v : State) : a.flow 0 v = v := by
  refine tendsto_nhds_unique (a.flow_limit 0 v) ?_
  simpa only [block,zero_smul,NormedSpace.exp_zero,lift_one] using! pad_cut_limit v

/-- The strong limit obeys the one-parameter group law for every
pair of real times. -/
theorem Axis.flow_add (a : Axis) (s t : ℝ) (v : State) :
    a.flow (s+t) v = a.flow s (a.flow t v) := by
  refine tendsto_nhds_unique (a.flow_limit (s+t) v) ?_
  simp only [add_block,lift_mul]
  exact variable_input (a.block_unitary s) (a.flow_limit t v) (a.flow_limit s _)

/-- A physical gate on the full number space is a surjective complex
linear isometry. -/
abbrev Gate := State ≃ₗᵢ[ℂ] State

/-- The kinetic or potential unitary with inverse given by the
negative-time pulse. -/
def Axis.pulse (a : Axis) (t : ℝ) : Gate where
  toFun := a.flow t
  map_add' := by
    intro v w
    refine tendsto_nhds_unique (a.flow_limit t (v+w)) ?_
    simp only [map_add]
    exact (a.flow_limit t v).add (a.flow_limit t w)
  map_smul' := by
    intro c v
    refine tendsto_nhds_unique (a.flow_limit t (c • v)) ?_
    simp only [map_smul,RingHom.id_apply]
    exact (a.flow_limit t v).const_smul c
  invFun := a.flow (-t)
  left_inv := by intro v; rw [← flow_add,neg_add_cancel,flow_zero]
  right_inv := by intro v; rw [← flow_add,add_neg_cancel,flow_zero]
  norm_map' := a.flow_norm t

/-- The pulse is unitary also in the adjoint formulation for
bounded maps on the infinite Hilbert space. -/
theorem gate_unitary (U : Gate) :
    (U : State →L[ℂ] State) ∈ unitary (State →L[ℂ] State) :=
  (Unitary.linearIsometryEquiv.symm U).property

/-- The limiting gate is the strong operator limit of the actual
position or momentum exponentials used in the matrix formula. -/
theorem Axis.pulse_limit (a : Axis) (t : ℝ) (v : State) :
    Tendsto (fun D => lift (a.block t D) v) atTop (𝓝 (a.pulse t v)) :=
  a.flow_limit t v

/-- The limiting unitary gate satisfies the group law in the
same multiplication order as a finite matrix product. -/
theorem Axis.pulse_add (a : Axis) (s t : ℝ) :
    a.pulse (s+t) = a.pulse s * a.pulse t := by
  exact LinearIsometryEquiv.ext (a.flow_add s t)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
