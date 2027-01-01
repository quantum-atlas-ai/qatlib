/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Accuracy
public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Tuned

@[expose] public section

/-!
# The all-bypass atom rules out a universal Poisson parameter

For an identity Hamiltonian at total scaled time log 2, the probability
of weight zero is at least 1/2 for every positive number of steps. Its
limit cannot be the zero atom of a Poisson law with parameter 3/2.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Filter

theorem weight_zero [DecidableEq A] (z : A) (a : Fin n → A) :
    count z a = 0 ↔ a = fun _ => z := by
  constructor
  · intro ha
    funext i
    by_contra hi
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => bit z (a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change bit z (a i) ≤ count z a at h
    simp [bit,hi,ha] at h
  · rintro rfl
    simp [count,bit]

/-- Actual probability of the event of Hamming weight zero on the
scalar example with n preparations. -/
def emptyMass (n : ℕ) (t : ℝ) :=
  ∑ a : Fin n → Option (Fin 1) × Label 1 1,
    if count (bypass 1 1) a = 0 then
      ‖beforeWord (scalarLists.rows t) none (zeroLabel 1 1) a‖^2 else 0

theorem empty_formula (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    emptyMass n t = 1/(1+t)^n := by
  rw [emptyMass,Finset.sum_eq_single (fun _ => bypass 1 1)]
  swap
  · intro a _ ha
    exact ite_eq_right (mt (weight_zero _ _).mp ha)
  swap
  · simp
  rw [ite_eq_left ((weight_zero _ _).mpr rfl)]
  simp only [before_word_law,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,bypass_law scalarLists ht,
    scalar_weight ht,scalar_mass]
  have hv : scalarLists.v = 0 := by
    have h := scalar_scale
    rw [Lists.scale,scalar_mass] at h
    linarith
  have he : Tuning.denominator 1 1 t = (1+t)^2 := by rw [Tuning.denominator]; ring
  rw [hv,mul_zero,add_zero,mul_one,he,← pow_mul,mul_comm 2 n,pow_mul]
  field_simp

/-- A uniform separation from the h=0 prediction of Eq. (104). -/
theorem empty_lower {t : ℝ} (ht : 0 ≤ t) (h : n*t = Real.log 2) :
    1/2 ≤ emptyMass n t := by
  rw [empty_formula n ht]
  have he := Real.add_one_le_exp t
  rw [add_comm] at he
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact (pow_le_pow_left₀ (by positivity) he n).trans_eq
    (by rw [← Real.exp_nat_mul,h,Real.exp_log zero_lt_two])

/-- No convergence to the fixed Poisson zero mass at the stated
segment length. -/
theorem equation104_false :
    ¬ Tendsto (fun r : ℕ => emptyMass (r+1) (Real.log 2 / ((r+1:ℕ):ℝ)))
      atTop (nhds (Real.exp (-3/2))) := by
  intro hh
  have he : (1:ℝ)/2 ≤ Real.exp (-3/2) := by
    apply ge_of_tendsto hh
    exact Eventually.of_forall fun r => empty_lower
      (div_nonneg (Real.log_pos one_lt_two).le (Nat.cast_nonneg _))
      (mul_div_cancel₀ _ (by positivity))
  rw [show (-3:ℝ)/2 = -(3/2) by ring,Real.exp_neg,← one_div] at he
  have hu : 2 < Real.exp (3/2) :=
    (Real.exp_log zero_lt_two).symm.trans_lt (Real.exp_lt_exp.mpr
      (by linarith only [Real.log_two_lt_d9]))
  exact (not_lt_of_ge he) (one_div_lt_one_div_of_lt zero_lt_two hu)

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
