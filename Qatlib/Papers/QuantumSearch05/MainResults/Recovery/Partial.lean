/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Registers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The query and partial diffusion used in the Section 5 comparison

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
namespace Partial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Fraction of marked data values. -/
def fraction (S : Finset I) : ℝ := S.card/(Fintype.card I:ℝ)

/-- Before the first query the data are uniform and the response bit is zero. -/
def seed (I : Type) [Fintype I] : QState (I × Bool) :=
  fun p => if p.2 then 0 else Uniform I p.1

omit [DecidableEq I] in
/-- The prepared state of the index and response registers has norm one. -/
theorem seed_unit [Nonempty I] : Normalized (seed I) := by
  have h : ∑ i, ‖Uniform I i‖^2 = 1 := normalized_uniform Fintype.card_pos
  unfold Normalized
  rw [Fintype.sum_prod_type]
  simpa [seed] using h

/-- A conventional Boolean membership query. -/
def mark (S : Finset I) : Equiv.Perm (I × Bool) where
  toFun p := (p.1,if p.1 ∈ S then !p.2 else p.2)
  invFun p := (p.1,if p.1 ∈ S then !p.2 else p.2)
  left_inv := by rintro ⟨x,b⟩;by_cases h : x ∈ S <;> simp [h]
  right_inv := by rintro ⟨x,b⟩;by_cases h : x ∈ S <;> simp [h]

/-- The reflecting vector is uniform only on the zero-response block. -/
def roundStep (S : Finset I) :=
  ReflectionAbout (outerProduct (seed I))*wire (mark S)

/-- The oracle followed by the partial reflection is unitary on both response sectors. -/
theorem round_unitary [Nonempty I] (S : Finset I) :
    roundStep S ∈ unitaryGroup (I × Bool) ℂ := by
  exact Submonoid.mul_mem _
    (reflectionAbout_unitary (isOrthogonalProjector_outerProduct seed_unit)) (wire_unitary _)

/-- The two signed marked components determine the unmarked amplitude. -/
def profile (S : Finset I) (b c : ℝ) : QState (I × Bool) := fun p =>
  (if p.2 then (if p.1 ∈ S then -(c:ℂ) else 0)
    else if p.1 ∈ S then (b:ℂ) else (b:ℂ)-c) * Uniform I p.1

/-- At depth zero the profile is exactly the prepared state. -/
theorem start (S : Finset I) : seed I = profile S 1 0 := by
  funext ⟨x,a⟩
  cases a <;> simp [seed,profile]

/-- Each query exchanges the two marked amplitudes and leaves unmarked data unchanged. -/
theorem query_apply (S : Finset I) (v : QState (I × Bool)) (x : I) (a : Bool) :
    (wire (mark S) *ᵥ v) (x,a) = v (x,if x ∈ S then !a else a) := wire_apply _ _ _

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
