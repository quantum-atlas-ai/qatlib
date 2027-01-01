/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Fresh

@[expose] public section

/-!
# Dilution by one ancillary qubit

The rotation acts on the new qubit alone. An acceptance amplitude larger
than one half can be reduced to one half exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

/-- Rotation amplitudes on false and true. -/
def amplitude (x : ℝ) (b : Bool) : ℝ := if b then Real.sqrt (1-x^2) else x

theorem amplitude_nonneg {x : ℝ} (hx : 0 ≤ x) (b : Bool) : 0 ≤ amplitude x b := by
  cases b
  · exact hx
  · exact Real.sqrt_nonneg _

theorem amplitude_sq {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ b, (amplitude x b)^2 = 1 := by
  have hp : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx h1)
  simp only [Fintype.sum_bool,amplitude,Bool.false_eq_true,ite_true,ite_false,
    Real.sq_sqrt hp]
  ring

/-- A single qubit tensor the system identity. -/
def dilute (D : ℕ) (x : ℝ) : Gate Bool D :=
  nonnegativePrepare (amplitude x) false ⊗ₖ (1 : Operator D)

theorem dilute_unitary (D : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    dilute D x ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.kronecker_mem_unitary
    (nonnegativePrepare_unitary _ _ (amplitude_nonneg hx) (amplitude_sq hx h1)) (one_mem _)

theorem dilute_entry (D : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    entry (dilute D x) false false = (x : ℂ) • (1 : Operator D) := by
  ext i j
  simp only [entry,dilute,Matrix.kronecker_apply,
    nonnegativePrepare_column _ _ (amplitude_nonneg hx),amplitude,Bool.false_eq_true,
    ite_false,Matrix.smul_apply,smul_eq_mul]

/-- The successful family with the additional qubit retained. -/
def kept (K : A → Operator D) (a : A × Bool) : Operator D :=
  if a.2 then 0 else K a.1

theorem kept_map [Fintype A] (K : A → Operator D) :
    MatrixMap.of_kraus (kept K) (kept K) = MatrixMap.of_kraus K K := by
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,Fintype.sum_bool,kept,Bool.false_eq_true,ite_true,ite_false,
    Matrix.zero_mul,LinearMap.add_apply,zero_add]

theorem dilute_branch [Fintype A] [DecidableEq A] (U : Gate A D) (z : A)
    (ok : A → Bool) {x : ℝ} (hx : 0 ≤ x) (a : A) :
    branch (fresh U (dilute D x)) (z,false) (fun p => ok p.1 && !p.2) (a,false) =
      (x : ℂ) • branch U z ok a := by
  rw [fresh_branch U _ z false ok Bool.not]
  simp only [branch,Bool.not_false,ite_true,dilute_entry _ hx,Matrix.smul_mul,Matrix.one_mul]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
