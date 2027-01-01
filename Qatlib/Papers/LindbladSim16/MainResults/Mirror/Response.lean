/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Sector
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Separating reflected output distributions

Each admissible slot has the same contribution. The total observable
probability of these disjoint retained labels separates changed table
entries for both of the post-preparation reflections.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mirror

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {K : Type} [Fintype K] [DecidableEq K]

theorem start_mass (b : Bool) (f : Table n) (r : ℕ) :
    ‖parallel r (load b f r) (origin n r) (origin n r)‖^2 = base b r ^ r := by
  rw [parallel,Matrix.of_apply,norm_prod,←Finset.prod_pow]
  simp only [origin,zero_entry,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem signal_mass (b : Bool) (f : Table n) (s : SignCube (Fin n)) (k : Fin r) :
    ‖parallel r (load b f r) (signal s k) (origin n r)‖^2 =
      base b r ^ r * (step r/2 * amplitude f (s,true)^2) := by
  rw [parallel,Matrix.of_apply,norm_prod,←Finset.prod_pow]
  let a := step r/2 * amplitude f (s,true)^2
  have he (i : Fin r) :
      ‖load b f r (signal s k i) (origin n r i)‖^2 =
        base b r * (if i = k then a else 1) := by
    by_cases h : i = k
    · subst i
      rw [signal,ite_eq_left rfl,origin,quadratic_entry,ite_eq_left rfl]
    · rw [signal,ite_eq_right h,origin,zero_entry,ite_eq_right h,mul_one]
  rw [Finset.prod_congr rfl (fun i _ => he i),Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Fintype.prod_ite_eq']

/-- Full-word transition probability after the designated conjugation. -/
def response (b : Bool) (f : Table n) (s : SignCube (Fin n)) (r : ℕ) :=
  ∑ k : Fin r, ‖mirror b f r (signal s k) (origin n r)‖^2

def multiple (b : Bool) (r : ℕ) := 2*Real.log 2*(base b r ^ r)^2

theorem response_eq (b : Bool) (f : Table n) (s : SignCube (Fin n)) (hr : 0 < r) :
    response b f s r = multiple b r * amplitude f (s,true)^2 := by
  simp only [response,transition,norm_mul,norm_star,norm_neg,Complex.norm_ofNat,mul_pow,
    signal_mass,start_mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [nsmul_eq_mul,multiple,←accumulated hr]
  ring

theorem multiple_lower (b : Bool) (hr : 0 < r) : 1/16 ≤ multiple b r := by
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (base_bound b hr) 2
  rw [multiple]
  linarith only [Real.log_two_gt_d9,mul_le_mul_of_nonneg_left hx (Real.log_pos one_lt_two).le]

theorem response_gap (b : Bool) {f f' : Table n} {s : SignCube (Fin n)}
    (h : f s ≠ f' s) (hr : 0 < r) :
    3*accuracy n < |response b f s r - response b f' s r| := by
  have hl := multiple_lower b hr
  rw [response_eq b f s hr,response_eq b f' s hr,←mul_sub,abs_mul,
    abs_of_nonneg (by linarith only [hl] : 0 ≤ multiple b r),gap h,accuracy]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  field_simp
  norm_num

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
