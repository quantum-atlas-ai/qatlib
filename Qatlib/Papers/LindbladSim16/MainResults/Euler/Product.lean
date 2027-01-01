/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Words
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Dual

@[expose] public section

/-!
# Trace defect of every Kraus word length

The product recurrence keeps all higher powers of the one-step defect.
This is needed when the successful column has norm greater than one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m r : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The cumulative Gram defect after n iterations of a Kraus family. -/
def errorGram (K : J → Operator D) (n : ℕ) : Operator D :=
  (∑ a : Fin n → J, (word K a)ᴴ * word K a) - 1

omit [DecidableEq J] in
/-- Product error recurrence before taking norms. -/
theorem errorGram_succ (K : J → Operator D) (n : ℕ) :
    errorGram K (n+1) = (∑ j, (K j)ᴴ * errorGram K n * K j) +
      ((∑ j, (K j)ᴴ * K j) - 1) := by
  rw [errorGram,word_gram,errorGram]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
  abel

/-- Uniform bound valid for every completely positive input family. -/
theorem cumulative_defect {K : J → Operator D} {b : ℝ}
    (h : ‖(∑ j, (K j)ᴴ * K j) - 1‖ ≤ b) (n : ℕ) :
    ‖errorGram K n‖ ≤ (1+b)^n-1 := by
  have hb := (norm_nonneg _).trans h
  have hg : ‖∑ j, (K j)ᴴ * K j‖ ≤ 1+b :=
    (norm_le_norm_sub_add _ (1 : Operator D)).trans
      ((add_le_add h l2_norm_one_le).trans_eq (add_comm _ _))
  induction n with
  | zero =>
    rw [errorGram,Fintype.sum_unique,word]
    simp
  | succ n ih =>
    rw [errorGram_succ]
    refine ((norm_add_le _ _).trans (add_le_add
      ((dual_bound _ _).trans (mul_le_mul hg ih (norm_nonneg _) (by positivity))) h)).trans_eq ?_
    rw [pow_succ]
    ring

namespace Spec

variable (S : Spec D m)

/-- Corrected Eq. (79) for the m + 1 actual Kraus operators. -/
theorem product_defect {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖errorGram (S.kraus t) n‖ ≤ (1+(t*S.size)^2)^n-1 :=
  cumulative_defect (S.defect_bound ht) n

/-- Eq. (78) for the original jump labels in chronological order. -/
theorem step_power (t : ℝ) (n : ℕ) :
    S.step t ^ n = MatrixMap.of_kraus
      (word (n := n) (S.kraus t)) (word (n := n) (S.kraus t)) :=
  kraus_power (S.kraus t) n

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
