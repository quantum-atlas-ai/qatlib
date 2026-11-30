/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.DisjointWorkspaceComposition

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath

namespace QatlibTests.DisjointWorkspaceComposeCoreRegression
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease.MeasuredTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.ResourceBounds.AsymBounds

/-! # Disjoint workspace composition regression

Consumers and decidable small instances: the LCU-style two-factor SELECT, the
randomized-stopping joint accounting, the sequential/lockstep peak trails, and
the stepwise contraction and clean rounds of the two-factor release pipeline.
-/

namespace DisjointWorkspaceCompose
open Matrix
open Qatlib.Concepts.ResourceBounds.AsymBounds (maxTrail)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.WorkspaceCleanRelease
open Qatlib.Concepts.AdversaryBounds.AdvDuality.DisjointWorkspaceComposition
set_option autoImplicit false
noncomputable section

-- The existing bridge under actual execution: the actual run of the compiled `lcuWord` yields exactly a single `wordTrace`.
example (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    measuredTraces (1 : Qatlib.Foundations.PureStateMath.Operator (2^1)) (compileWord 1 (lcuWord (0 : Fin 1))) ρ
      = [wordTrace (1 : Qatlib.Foundations.PureStateMath.Operator (2^1)) (lcuWord (0 : Fin 1)) ρ] :=
  compileWord_measured _ _ ρ

-- Count additions: the concrete values are decidable.
example : (jointSeqResources (lcuWord (0 : Fin 1)) (lcuWord (0 : Fin 1))).queries = 2 := rfl

example : (jointSeqResources (lcuWord (0 : Fin 1)) (lcuWord (0 : Fin 1))).macroGates = 8 := rfl

example : (jointSeqResources (lcuWord (0 : Fin 1)) (lcuWord (0 : Fin 1))).peakSpace = 3 := rfl

example : (jointStackResources (lcuWord (0 : Fin 1)) (lcuWord (0 : Fin 1))).peakSpace = 4 := rfl

-- The concrete shapes of the sequentially scheduled trail and the lockstep trail.
example : seqLiveTrail (lcuWord (0 : Fin 1)) (lcuWord (0 : Fin 1))
    = [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0] := by
  rw [seqLiveTrail, liveTrailOf_lcuWord]
  rfl

example : stackTrail (liveTrailOf (lcuWord (0 : Fin 1))) (liveTrailOf (lcuWord (0 : Fin 1)))
    = [0, 0, 2, 2, 2, 2, 2, 0] := by
  rw [liveTrailOf_lcuWord]
  rfl

example : maxTrail (stackTrail (liveTrailOf (lcuWord (0 : Fin 1)))
      (liveTrailOf (lcuWord (0 : Fin 1)))) = 2 := by
  rw [liveTrailOf_lcuWord]
  rfl

-- Commutation: the first conjunct of the LCU consumer (actual words, arbitrary joint input).
example (U₁ : Qatlib.Foundations.PureStateMath.Operator (2^1)) (U₂ : Qatlib.Foundations.PureStateMath.Operator (2^1))
    (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1*1)*(2^1*1))) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (tensorLiftL (wordMatrix U₁ (lcuWord (0 : Fin 1))))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (tensorLiftR (wordMatrix U₂ (lcuWord (0 : Fin 1)))) ρ)
      = Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (tensorLiftR (wordMatrix U₂ (lcuWord (0 : Fin 1))))
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch (tensorLiftL (wordMatrix U₁ (lcuWord (0 : Fin 1)))) ρ) :=
  (lcu_select_consumer (0 : Fin 1) (0 : Fin 1) U₁ U₂ ρ).1

-- The randomized-stopping consumer: the joint queries of the rejected branch equal `h` plus the second factor's queries.
example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (stopJointResources 1 1 (rejectedTrace U (0 : Fin 1) 3 ρ) (lcuWord (0 : Fin 1))).queries = 4 := by
  have h := (stopping_joint_consumer (0 : Fin 1) 3 U U (lcuWord (0 : Fin 1)) ρ ρ).2.2.2
  have hq : wordQueries (lcuWord (0 : Fin 1)) = 1 := rfl
  rw [hq] at h
  exact h

-- The trail structure of the randomized-stopping execution and the per-trace paired accounting.
example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1)) :
    (stopMeasured U (0 : Fin 1) 3 ρ).length = 4 :=
  (stopping_joint_consumer (0 : Fin 1) 3 U U (lcuWord (0 : Fin 1)) ρ ρ).1

example (U : Qatlib.Foundations.PureStateMath.Operator (2^1)) (ρ : Qatlib.Foundations.PureStateMath.Operator ((2^1)*1))
    (t : MeasuredTrace (2^1)) (ht : t ∈ stopMeasured U (0 : Fin 1) 3 ρ) :
    (stopJointResources 1 1 t (lcuWord (0 : Fin 1))).queries = t.native.queries + 1 := by
  have h := ((stopping_joint_consumer (0 : Fin 1) 3 U U (lcuWord (0 : Fin 1)) ρ ρ).2.2.1 t ht).1
  have hw : ((wordTrace U (lcuWord (0 : Fin 1)) ρ).resources 1).queries = 1 := rfl
  rw [hw] at h
  exact h

-- Stepwise contraction of the reference error and the clean round (arbitrary reference dimension).
example (r : ℕ)
    (X : Matrix (Fin r × (Fin ((2^1)*2) × Fin ((2^1)*2)))
      (Fin r × (Fin ((2^1)*2) × Fin ((2^1)*2))) ℂ) (hX : X.IsHermitian) :
    (releaseFirst (2^1) (2^1) r (releaseSecond (2^1) (2^1) r X)).traceNorm ≤ X.traceNorm :=
  release_stepwise_traceNorm _ _ _ X hX

example (r : ℕ)
    (ρ : Matrix (Fin r × (Fin ((2^1)*1) × Fin ((2^1)*1)))
      (Fin r × (Fin ((2^1)*1) × Fin ((2^1)*1))) ℂ) :
    releaseFirst (2^1) (2^1) r (releaseSecond (2^1) (2^1) r
      (jointAllocate (2^1) (2^1) r ρ)) = ρ :=
  release_stepwise_clean _ _ _ _

end

end DisjointWorkspaceCompose

end QatlibTests.DisjointWorkspaceComposeCoreRegression
