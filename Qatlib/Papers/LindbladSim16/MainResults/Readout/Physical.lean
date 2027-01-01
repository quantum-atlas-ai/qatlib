/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Readout.Project

@[expose] public section

/-!
# Indicator probabilities and the actual chronological Kraus product
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Readout

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

variable {J : Type} [Fintype J]

private theorem scaled (a : ℝ) (V : Matrix J (Fin D) ℂ) (X : Operator D) :
    ((a:ℂ) • V * X * ((a:ℂ) • V)ᴴ).trace.re = a^2 * (V * X * Vᴴ).trace.re := by
  simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,sq]

theorem trace_gain (K : J → Operator D) (X : Operator D) :
    (columns K * X * (columns K)ᴴ).trace = (MatrixMap.of_kraus K K X).trace := by
  rw [cyclic,columns_gram,Finset.sum_mul]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_comm (K j * X),Matrix.mul_assoc]


variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
  (R : Rows D J A) (i : J) (z : A)

/-- Joint indicator test, leaving all purifier labels unrestricted. -/
def records (r : ℕ) (X : Operator D) :=
  event (series (R.circuit i z) r) (fun _ => (i,z)) (Circuit.all (passed z)) X

theorem records_probability (hp : 0 < R.weight) (r : ℕ) (hρ : IsDensityOperator ρ) :
    0 ≤ records R i z r ρ ∧ records R i z r ρ ≤ 1 := by
  exact probability (series_unitary (R.circuit_unitary i z hp) r)
    (fun _ => (i,z)) (Circuit.all (passed z)) hρ

/-- The measurement reads the trace of the ordered product map
multiplied by the power of the success parameter. -/
theorem records_eq (r : ℕ) (X : Operator D) :
    records R i z r X = (1/R.weight)^r *
      (((MatrixMap.of_kraus R.op R.op : Module.End ℂ (Operator D)) ^ r) X).trace.re := by
  have hs := series_scaled _ _ _ _ _ (single_branch R i z) (n:=r)
  have he := indicator_scaled _ _ _ hs
  have hc : (R.root:ℂ)⁻¹^r = (((R.root⁻¹)^r:ℝ):ℂ) := by simp
  unfold records event
  dsimp only
  rw [he,hc,scaled,trace_gain,← kraus_power,Rows.padded_map,← pow_mul,
    mul_comm r,pow_mul,inv_pow,Rows.root_sq,one_div]

end Qatlib.Papers.LindbladSim16.MainResults.Readout
