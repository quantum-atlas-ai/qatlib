/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LatentPQCTran26.UnivSteps.FiniteLatentTransport
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LatentPQCTran26.UnivSteps
open scoped BigOperators Matrix.Norms.L2Operator

private noncomputable def latentLaw : FinDist Bool where
  prob b := if b then 1 / 3 else 2 / 3
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def swapInputs : (Bool × Bool) → (Bool × Bool) := Equiv.swap (false, false) (true, false)

/-- Swapping the two basis labels twice fixes the joint input. -/
private theorem swapInputs_involutive : Function.Involutive swapInputs :=
  Equiv.swap_apply_self (false, false) (true, false)

private def routedGate (b : Bool) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  if b then permMatrix swapInputs else 1

/-- Both routes of the two-label decoder are unitary. -/
private theorem routedGate_unitary (b : Bool) :
    routedGate b ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  cases b
  · exact Submonoid.one_mem _
  · exact permMatrix_unitary swapInputs_involutive

/-- The nonuniform shared-latent plan charges only the branch whose gate changes. -/
example :
    (sharedLatentPlan latentLaw true false = 0) ∧
      (∑ i, ∑ j, sharedLatentPlan latentLaw i j *
        ((reducedDecoderState (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (Ket (false, false)) - reducedDecoderState (routedGate j)
          (Ket (false, false))).traceNorm / 2)) ≤
        (1 / 3 : ℝ) * ‖(1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) - permMatrix swapInputs‖ := by
  have h := shared_latent_transport_le latentLaw
    (fun _ => (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) routedGate
    (fun _ => Submonoid.one_mem _) routedGate_unitary
    (Ket (false, false)) (normalized_ket (false, false))
  refine ⟨by simp [sharedLatentPlan], ?_⟩
  simpa [Fintype.sum_bool, latentLaw, routedGate] using h.2.2.2
