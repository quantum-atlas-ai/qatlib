/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpinChainMix26.RapidMixing.RapidMixingPetzCoreDefs
public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorRegisters

@[expose] public section

/-!
# The adjoint of a Petz heat-bath update

[Kim2026], Proposition 2.10, gives the block update in the Heisenberg
picture. The cut orders the complement before the refreshed block,
so the adjoint puts the identity on the second tensor factor.

<https://arxiv.org/html/2610.01190v1>
-/

namespace Qatlib.Papers.SpinChainMix26.RapidMixing

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.SpinChainMix26.RapidMixing.RapidMixingPetzCoreDefs
open scoped Kronecker

set_option autoImplicit false
set_option warningAsError true

/-- Lifting an observable by the identity is dual to the partial trace of the discarded factor. -/
private theorem trace_lift_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (e : I ≃ J × K) (W : Matrix J J ℂ) (X : Matrix I I ℂ) :
    (partitionLift e W * X).trace = (W * partitionReduce e X).trace := by
  classical
  have hlift : Matrix.reindex e e (partitionLift e W) = W ⊗ₖ (1 : Matrix K K ℂ) := by
    ext i j
    simp [partitionLift, Matrix.reindex_apply]
  calc
    _ = (Matrix.reindex e e (partitionLift e W * X)).trace := by
      rw [Matrix.reindex_apply, Matrix.trace_submatrix]
    _ = ((W ⊗ₖ (1 : Matrix K K ℂ)) * Matrix.reindex e e X).trace := by
      change (Matrix.reindexAlgEquiv ℂ ℂ e (partitionLift e W * X)).trace = _
      rw [map_mul]
      change (Matrix.reindex e e (partitionLift e W) * Matrix.reindex e e X).trace = _
      rw [hlift]
    _ = _ := by
      rw [← Matrix.traceRight_trace, traceRight_mul_local]
      rfl

/-- Cycle the outer factors of a sandwich to the other argument of the trace pairing. -/
private theorem trace_sandwich {I : Type*} [Fintype I]
    (S X Y : Matrix I I ℂ) :
    (S * X * S * Y).trace = (X * (S * Y * S)).trace := by
  calc
    _ = (S * (X * (S * Y))).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * (S * Y)) * S).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The explicit adjoint, obtained by sandwiching the observable, reducing over the block,
and lifting the reweighted complement observable back to the whole chain. -/
noncomputable def petzHeisenberg {n b d : ℕ} (cut : PetzCut n b)
    (σ A : Operator (d ^ n)) : Operator (d ^ n) :=
  let e := cut.matrixEquiv (d := d)
  let R := hermInvSqrt (PartialTrace (Matrix.reindex e e σ))
  let S := hermSqrt σ
  partitionLift e (R * partitionReduce e (S * A * S) * R)

/-- The explicit Heisenberg update is trace-dual to the Petz heat bath
([Kim2026], Proposition 2.10, Eqs. (30)–(32)). The observable lift includes the
identity on the full refreshed block. -/
theorem petz_heisenberg_trace_dual {n b d : ℕ} (cut : PetzCut n b)
    (σ ρ A : Operator (d ^ n)) :
    (petzHeatBath (d := d) cut σ ρ * A).trace =
      (ρ * petzHeisenberg (d := d) cut σ A).trace := by
  let e := cut.matrixEquiv (d := d)
  let R := hermInvSqrt (PartialTrace (Matrix.reindex e e σ))
  let S := hermSqrt σ
  change (S * partitionLift e (R * partitionReduce e ρ * R) * S * A).trace =
    (ρ * partitionLift e (R * partitionReduce e (S * A * S) * R)).trace
  rw [trace_sandwich, trace_lift_mul, trace_sandwich,
    Matrix.trace_mul_comm ρ, trace_lift_mul, Matrix.trace_mul_comm (partitionReduce e ρ)]

end Qatlib.Papers.SpinChainMix26.RapidMixing
