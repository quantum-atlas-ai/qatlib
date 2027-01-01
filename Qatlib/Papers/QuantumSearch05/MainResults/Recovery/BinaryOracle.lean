/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Clean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-space unitary query with three clean binary work bits

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Bits
variable {I : Type} [DecidableEq I]

/-- The marked permutation cycles labels 0 to 5 and fixes both padding states. -/
def controlled (S : Finset I) : Equiv.Perm (I × Triple) where
  toFun p := (p.1,if p.1 ∈ S then cycle p.2 else p.2)
  invFun p := (p.1,if p.1 ∈ S then cycle.symm p.2 else p.2)
  left_inv := by
    rintro ⟨x,b⟩
    by_cases h : x ∈ S <;> simp [h]
  right_inv := by
    rintro ⟨x,b⟩
    by_cases h : x ∈ S <;> simp [h]

variable [Fintype I]

/-- One oracle call on a basis state in the physical six-level encoding. -/
theorem basis (S : Finset I) (x : I) (b : Fin 6) :
    wire (controlled S) *ᵥ Ket (x,encode b) =
      Ket (x,encode (if x ∈ S then b+1 else b)) := by
  rw [wire_ket]
  by_cases h : x ∈ S <;> simp [controlled,h,cycle_apply]

/-- The action outside the physical subspace is specified on both unused labels. -/
theorem padding (S : Finset I) (x : I) (b : Bool) :
    wire (controlled S) *ᵥ Ket (x,((true,true),b)) = Ket (x,((true,true),b)) := by
  rw [wire_ket]
  simp [controlled,cycle_unused]

/-- The six-level phase action holds inside the three-bit embedding. -/
theorem active_action (S : Finset I) (v : QState I) :
    wire (controlled S) *ᵥ active v = active (sourcePhaseShift (Projector S) *ᵥ v) := by
  funext ⟨x,b⟩
  rw [wire_apply]
  change v x*padded (if x ∈ S then cycle.symm b else b) =
    (sourcePhaseShift (Projector S) *ᵥ v) x*padded b
  rw [phase_on]
  by_cases h : x ∈ S
  · rw [ite_eq_left h,ite_eq_left h,padded_back]
    ring
  rw [ite_eq_right h,ite_eq_right h]

/-- The full circuit loads, queries and unloads the clock. -/
def cleanOracle (S : Finset I) :=
  onBits preparationᴴ * wire (controlled S) * onBits preparation

/-- On arbitrary inputs the complete operation is unitary. -/
theorem clean_unitary (S : Finset I) :
    cleanOracle S ∈ unitaryGroup (I × Triple) ℂ := by
  have ha : preparationᴴ ∈ unitaryGroup Triple ℂ := by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact preparation_unitary.2
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (parallel (Submonoid.one_mem _) ha) (wire_unitary (controlled S)))
    (parallel (Submonoid.one_mem _) preparation_unitary)

/-- Exact action and restoration, for every superposition on the data register. -/
theorem clean_action (S : Finset I) (v : QState I) :
    cleanOracle S *ᵥ blank v = blank (sourcePhaseShift (Projector S) *ᵥ v) := by
  rw [cleanOracle,← Matrix.mulVec_mulVec,load,← Matrix.mulVec_mulVec,active_action,clear]

/-- The inverse query restores the same zero workspace. -/
theorem clean_inverse (S : Finset I) (v : QState I) :
    (cleanOracle S)ᴴ *ᵥ blank v = blank ((sourcePhaseShift (Projector S))ᴴ *ᵥ v) := by
  have hp : sourcePhaseShift (Projector S) ∈ unitaryGroup I ℂ :=
    LCUFixedPoint.phase_unitary (projector_isOrthogonalProjector S)
  have ht : sourcePhaseShift (Projector S)*(sourcePhaseShift (Projector S))ᴴ = 1 := hp.2
  have hs : (cleanOracle S)ᴴ*cleanOracle S = 1 := (clean_unitary S).1
  have h := clean_action S ((sourcePhaseShift (Projector S))ᴴ *ᵥ v)
  rw [Matrix.mulVec_mulVec,ht,one_mulVec] at h
  rw [← h,Matrix.mulVec_mulVec,hs,one_mulVec]

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
