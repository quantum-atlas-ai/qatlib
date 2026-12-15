/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.CleanRegister
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.QuerySpaceExtensions

@[expose] public section

/-!
# Hybrid distance with unrestricted finite workspace gates

Each query acts on the base register and leaves the workspace untouched. Known gates may act
jointly on both registers. The Hilbert-space distance between the two runs is bounded by the
actual query count times the base oracle's Euclidean operator-norm gap. The statement concerns
forward calls in one coherent circuit word.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J]

/-- The hybrid bound on the joint run has coefficient one for every finite clean ancilla.
The fixed gates may mix the base and workspace registers. -/
theorem clean_workspace_hybrid_distance (U V : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (C : Circuit (I × J)) (hC : IsUnitaryCircuit C)
    (ψ : QState I) (hψ : Normalized ψ) (j₀ : J) :
    ‖toEuclidean_fromVec (Run (TensorGate U (1 : Matrix J J ℂ)) C (TensorState ψ (Ket j₀))) -
      toEuclidean_fromVec (Run (TensorGate V (1 : Matrix J J ℂ)) C (TensorState ψ (Ket j₀)))‖
      ≤ (QueryCount C : ℝ) * ‖U - V‖ := by
  let _ : Nonempty J := ⟨j₀⟩
  have h := unitaryHybridDistance_fixed (TensorGate U (1 : Matrix J J ℂ)) (TensorGate V 1)
    C (TensorState ψ (Ket j₀)) (QueryCount C)
    (tensorGate_unitary hU (Submonoid.one_mem _))
    (tensorGate_unitary hV (Submonoid.one_mem _)) hC
    (normalized_tensorState hψ (normalized_ket j₀)) le_rfl
  change _ ≤ (QueryCount C : ℝ) * ‖TensorGate U (1 : Matrix J J ℂ) - TensorGate V 1‖ at h
  rwa [(l2_tensor_ancilla_error (J := J) U V).1] at h

/-- Any specified Euclidean separation of the two runs forces a query lower bound in
terms of the base oracle gap, uniformly over the finite workspace. -/
theorem clean_workspace_queries_ge_of_separation (U V : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hgap : 0 < ‖U - V‖) (C : Circuit (I × J)) (hC : IsUnitaryCircuit C)
    (ψ : QState I) (hψ : Normalized ψ) (j₀ : J) {δ : ℝ}
    (hsep : δ ≤
      ‖toEuclidean_fromVec (Run (TensorGate U (1 : Matrix J J ℂ)) C (TensorState ψ (Ket j₀))) -
       toEuclidean_fromVec (Run (TensorGate V (1 : Matrix J J ℂ)) C (TensorState ψ (Ket j₀)))‖) :
    δ / ‖U - V‖ ≤ (QueryCount C : ℝ) :=
  (div_le_iff₀ hgap).mpr (hsep.trans (clean_workspace_hybrid_distance U V hU hV C hC ψ hψ j₀))

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
