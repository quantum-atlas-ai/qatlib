/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ShadowModels.UStatBackend.ReceivedStatistics.SignedCollisionEstimator
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for the Signed Collision Estimator

Consumes the signed-collision estimator on concrete records: the record state and its normalization, the Born record mean, the residual mean, and the signal bounds are each discharged as stated on real data.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Foundations.PureStateMath
namespace QatlibTests.SignedEstimatorRegression
open Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator
open scoped BigOperators
example (n : ℕ) (hn : 2 ≤ n) :
    (∑ w : Fin n → Unit × Bool, (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.signedRecordLaw (fun _ => 0) (by simp)).probOf w *
      Qatlib.Concepts.ShadowModels.UStatBackend.pairUStatistic (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.residualCollision 1 0 (fun _ => 0)) w) = 0 := by
  have h := Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.actual_mean (S:=Unit) (fun _ => 0) (fun _ => 0) 1 0 (by simp) n hn
  simpa [Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.residualMean] using h
example : Qatlib.Concepts.ShadowModels.UStatBackend.pairUStatistic (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.residualCollision 1 0 (fun _ : Unit => 0))
    (![((),false),((),true)] : Fin 2 → Unit × Bool) = -1 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.pairUStatistic,Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelSum,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.residualCollision,Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.recordSign,List.ofFn_succ,Fin.last]
example : Qatlib.Concepts.ShadowModels.UStatBackend.pairUStatistic (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.residualCollision 2 0 (fun _ : Unit => 0))
    (![((),false),((),false)] : Fin 2 → Unit × Bool) = 4 := by
  norm_num [Qatlib.Concepts.ShadowModels.UStatBackend.pairUStatistic,Qatlib.Concepts.ShadowModels.UStatBackend.pairKernelSum,Qatlib.Concepts.ShadowModels.UStatBackend.pairIndexList,Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.residualCollision,Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.recordSign,List.ofFn_succ,Fin.last]
example (v : Fin 3 → Qatlib.Foundations.PureStateMath.QState Bool) (hv : ∀ x, Qatlib.Foundations.PureStateMath.Normalized (v x)) :
    Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.recordState v) := Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.record_normalized v hv
example (v : Fin 3 → Qatlib.Foundations.PureStateMath.QState Bool) (hv : ∀ x, Qatlib.Foundations.PureStateMath.Normalized (v x)) (r : Fin 3 × Bool) :
    Qatlib.Foundations.PureStateMath.BornProb (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.recordState v) r = (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionStatistics.signedRecordLaw (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.signal v) (Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.signal_bounds v hv)).prob r :=
  Qatlib.Concepts.ShadowModels.UStatBackend.SignedCollisionEstimator.born_record_mass v hv r
end QatlibTests.SignedEstimatorRegression
