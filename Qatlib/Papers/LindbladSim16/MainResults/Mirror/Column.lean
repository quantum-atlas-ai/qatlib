/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Load

@[expose] public section

/-!
# An address visible to both control reflections

Use the drift's quadratic term for the selected jump. It has the same
purifier label as bypass and a nontrivial indicator. Its relative weight
in the vacuum column is the same for P₀ and P₁.
-/

set_option autoImplicit false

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

/-- The L†L term of the true-side jump in the no-jump Kraus row. -/
def quadratic (s : SignCube (Fin n)) : Letter n :=
  (none,.inr (.inr (label n (s,true),0,0)))

theorem quadratic_ne (s : SignCube (Fin n)) : quadratic s ≠ unit n := by
  simp [quadratic,unit,bypass,zeroLabel]

/-- Single-slot probabilities of the vacuum control symbol. -/
def base (b : Bool) (r : ℕ) :=
  if b then (1+step r/2)/(1+2*step r+(step r/2)^2) else 1/(1+step r/2)

theorem base_pos (b : Bool) (r : ℕ) : 0 < base b r := by
  have ht := step_nonneg r
  rw [base]
  split <;> positivity

theorem base_bound (b : Bool) (hr : 0 < r) : 1/4 ≤ base b r ^ r := by
  have ht := step_nonneg r
  have ha : 1 ≤ (1+step r/2)^r := one_le_pow₀ (by linarith only [ht])
  have hb := partition_le hr
  cases b
  · have hc : (1+step r/2)^r ≤ partition r :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht,sq_nonneg (step r/2)]) _
    rw [base,ite_eq_right (by decide),div_pow,one_pow,
      le_div_iff₀ (zero_lt_one.trans_le ha)]
    linarith only [hb,hc]
  · rw [base,ite_eq_left rfl,div_pow,le_div_iff₀ (by positivity)]
    rw [partition] at hb
    linarith only [ha,hb]

theorem mass_zero (f : Table n) (r : ℕ) :
    ((data f).rows (step r)).mass none = 1+step r/2 := by
  rw [Lists.drift_mass _ (step_nonneg r),zero_energy,total_jump]
  ring

theorem law (b : Bool) (f : Table n) (r : ℕ) (a : Indicator n) :
    ‖load b f r (none,a) (unit n)‖^2 =
      base b r * ‖((data f).rows (step r)).coeff none a‖ := by
  have ht := step_nonneg r
  cases b
  · have hm : 0 < ((data f).rows (step r)).mass none := by
      rw [mass_zero]
      positivity
    rw [load_entry,purify,ite_eq_right (by decide)]
    change ‖(1 : Matrix (Purifier n) (Purifier n) ℂ) none none *
      prepare f r none a (zeroLabel _ _)‖^2 = _
    rw [Matrix.one_apply_eq,one_mul,prepare]
    rw [ite_eq_left hm,coefficientPrepare,nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt
        (div_nonneg (norm_nonneg _) (coefficientMass_nonneg _))]
    change _ / ((data f).rows (step r)).mass none = _
    rw [mass_zero,base,ite_eq_right (by decide)]
    ring
  · rw [loaded,before_law,Truncation.law]
    dsimp only
    rw [mass_zero,Lists.weight_eq _ ht,normalized,zero_energy,base,ite_eq_left rfl]
    ring

theorem zero_entry (b : Bool) (f : Table n) (r : ℕ) :
    ‖load b f r (unit n) (unit n)‖^2 = base b r := by
  have h := law b f r (zeroLabel _ _)
  change ‖load b f r (unit n) (unit n)‖^2 = base b r * ‖(1:ℂ)‖ at h
  simpa using h

theorem quadratic_entry (b : Bool) (f : Table n) (r : ℕ) (s : SignCube (Fin n)) :
    ‖load b f r (quadratic s) (unit n)‖^2 =
      base b r * (step r/2 * amplitude f (s,true)^2) := by
  rw [quadratic,law]
  simp only [Lists.rows,Lists.coeff,data,Equiv.symm_apply_apply,norm_mul,norm_div,
    norm_neg,Complex.norm_of_nonneg (step_nonneg r),Complex.norm_ofNat,norm_star,
    Complex.norm_of_nonneg (amplitude_pos _ _).le,sq]

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
