/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Weight
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Timing

@[expose] public section

/-!
# The control distribution immediately before selection

The input on the purifier has squared amplitudes proportional to sⱼ².
The conditional indicator probabilities introduce a factor 1/sⱼ for a
positive-mass row. The zero-mass case contributes no probability.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

variable [Fintype J] [Fintype A] (R : Rows D J A)

/-- Unnormalized squared amplitude at one joint control label. -/
def law (p : J × A) := R.mass p.1 * ‖R.coeff p.1 p.2‖

omit [Fintype J] in
theorem law_nonneg (p : J × A) : 0 ≤ law R p :=
  mul_nonneg (R.mass_nonneg _) (norm_nonneg _)

theorem total_law : ∑ p, law R p = R.weight := by
  rw [Fintype.sum_prod_type,Rows.weight]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [law,← Finset.mul_sum,sq]
    rfl

variable [DecidableEq J] [DecidableEq A]

/-- Purifier preparation followed by the conditional coefficient
preparation. A vanishing row uses the identity. -/
def before (j₀ : J) (z : A) (p : J × A) :=
  nonnegativePrepare R.mu j₀ p.1 j₀ *
    (if 0 < R.mass p.1 then coefficientPrepare (R.coeff p.1) z else 1) p.2 z

theorem before_law (j₀ : J) (z : A) (p : J × A) :
    ‖before R j₀ z p‖^2 = law R p / R.weight := by
  rw [before,law,nonnegativePrepare_column _ _ R.mu_nonneg]
  split
  next hp =>
    rw [coefficientPrepare,nonnegativePrepare_column _ _ (fun _ => Real.sqrt_nonneg _),
      norm_mul,mul_pow,Complex.norm_of_nonneg (R.mu_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt
        (div_nonneg (norm_nonneg _) (coefficientMass_nonneg _)),Rows.mu,div_pow,R.root_sq]
    change R.mass p.1 ^ 2 / R.weight * (‖R.coeff p.1 p.2‖ / R.mass p.1) = _
    rw [div_mul_eq_mul_div,sq,mul_assoc,mul_div_cancel₀ _ hp.ne']
  next hp =>
    have hz := le_antisymm (le_of_not_gt hp) (R.mass_nonneg p.1)
    simp [Rows.mu,hz]

theorem before_normalized (j₀ : J) (z : A) (hp : 0 < R.weight) :
    ∑ p, ‖before R j₀ z p‖^2 = 1 := by
  simp only [before_law,← Finset.sum_div,total_law,div_self hp.ne']

/-- Independent preparation of n controls, prior to the controlled gates. -/
def beforeWord (j₀ : J) (z : A) (a : Fin n → J × A) := ∏ i, before R j₀ z (a i)

theorem before_word_law (j₀ : J) (z : A) (a : Fin n → J × A) :
    ‖beforeWord R j₀ z a‖^2 = (∏ i, law R (a i)) / R.weight^n := by
  simp only [beforeWord,norm_prod,← Finset.prod_pow,before_law,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
