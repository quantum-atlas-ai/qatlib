/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdversaryBounds.AdvDuality.StoppingReferenceTransport

@[expose] public section


namespace QatlibTests.StoppingPolicyCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasPrepare
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.ChargedSampler
open Qatlib.Concepts.AdversaryBounds.AdvDuality.StopPolicy
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-!
# Strict regression for the reference transport of the stopping construction.

The regression consumes the *actual* construction of
`QAtlaslib.Foundations.Execution.StoppingReferenceTransport`: the
stopping policy with its checkable non-Zeno condition, the first-stop transport
of the macro-time first-stop mass, the same-path charged point mass and the
never-stop mass, the charge-aware event transport of a result event, and the
charged fair-bit sampler with its fair-bit / bit-time / space record.

It does not import the anchor `MeasurementCompositionCompletionRegression`, it
does not copy published test statements, and it does not create a new top-level
test directory.
-/

set_option autoImplicit false

namespace Tests.StoppingPolicyJointLawRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ZeroCostLimit.FirstHitMass
open scoped ENNReal BigOperators

/-- The stopping-policy endpoint of this construction: the never semantics of a possibly
zero-cost stopping policy, the checkable non-Zeno condition, the first-stop
output/cost/truncation joint law, and the real zero-cost-loop and positive-cost
consumers. -/
def StoppingPolicyJointLaw : Prop := Clause14Claim

/-- The paid-walk endpoint of this construction: the normalized post-state mixture of
the actual paths, the unnormalized completely positive event map and the event
probability of the same path, the retained pending residual, and the same-state
downstream consumers. -/
def PaidWalkEventAndPostState : Prop := PaidWalkClaim

/-- The charged-sampler endpoint of this construction: the finite-precision fair-bit
sampler law and its charged cost, the tail-truncation contract, and the
resource transport of the retained reference and the executed prefix. -/
def ChargedSamplerAndResourceTransport : Prop := Clause16Claim

/-- The complete stopping-policy endpoint is inhabited by this construction. -/
theorem stopping_policy_joint_law : StoppingPolicyJointLaw := clause14_complete

/-- The complete paid-walk endpoint is inhabited by this construction. -/
theorem paid_walk_event_and_post_state : PaidWalkEventAndPostState := walkGoal_complete

/-- The complete charged-sampler endpoint is inhabited by this construction. -/
theorem charged_sampler_and_resource_transport : ChargedSamplerAndResourceTransport := clause16_complete

/-- The stopping policy of a run carries its own charge ledger, and the
checkable non-Zeno condition of that ledger is exactly the positive-charge
condition. -/
theorem policy_zeno_check :
    (StopPolicy.mk (next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext)
      (cost := fun _ => 1)).zenoCheck = true ∧
      (StopPolicy.mk (next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext)
        (cost := fun _ => 1)).zenoFree := by
  constructor
  · show nonZenoCheck (fun _ : Bool => 1) = true
    exact (clause14_nonZenoCheck_iff Bool (fun _ => 1)).mpr (fun s => by simp)
  · show positiveCharge (fun _ : Bool => 1)
    intro s
    simp

/-- The first-stop transport of the policy records the macro-time first-stop
mass, the same-path charged point mass and the never-stop mass of the same run. -/
theorem first_stop_transport_counts :
    (policyFirstStop (P := StopPolicy.mk
        (next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext) (cost := fun _ => 0))
      (cfg := Sum.inr true) (o := ()) (k := 0)).macroMass = 1 ∧
      (policyFirstStop (P := StopPolicy.mk
        (next := Qatlib.Concepts.StoppingCore.InterruptBridge.zeroCountdownNext) (cost := fun _ => 0))
        (cfg := Sum.inr true) (o := ()) (k := 0)).neverMass = 0 := by
  constructor
  · exact clause14_zero_cost_consumers.1
  · exact clause14_zero_cost_consumers.2.2.1

/-- The fair-bit sampler of a two-bit tape decodes to its outcome with the
exact finite-precision law, and the charged run pays the declared fair-bit
cost on every path. -/
theorem fair_bit_sampler_law :
    bitDecodeSampler (fun w : Bool → Bool => w false) true =
      ((Finset.univ.filter (fun w : Bool → Bool => w false = true)).card : ℝ≥0∞) / (2 ^ 2) ∧
      CostedLaw.expectedCost
          (samplerCharge 2 (bitDecodeSampler (fun w : Bool → Bool => w false))) = 2 := by
  constructor
  · exact clause16_sampler_law (fun w : Bool → Bool => w false) true
  · exact clause16_sampler_expected_cost (fun w : Bool → Bool => w false)

/-- The charged sampler of this construction keeps the sampler law and pays the
price of the realised outcome on the same path. -/
theorem charged_sampler_same_path :
    (ChargedSampler.mk (price := fun _ => 3) (law := PMF.pure (true : Bool))
      (bits := 1)).chargedLaw.map Prod.fst = PMF.pure (true : Bool) := by
  exact clause16_charged_sampler_marginal _

end Tests.StoppingPolicyJointLawRegression

end QatlibTests.StoppingPolicyCoreRegression
