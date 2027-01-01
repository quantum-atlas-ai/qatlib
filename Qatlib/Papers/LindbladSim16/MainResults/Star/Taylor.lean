/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Channels
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Continuity

@[expose] public section

/-!
# Low-degree operator Taylor bounds for a skew exponent

The exponential of an anti-Hermitian matrix is unitary along the full
real line. This removes any exponential growth factor from the first
three Taylor remainder estimates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

private theorem derivative (A : Matrix I I ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u : ℝ => NormedSpace.exp (u • A)) t =
      A^n * NormedSpace.exp (t • A) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv n (fun u : ℝ => NormedSpace.exp (u • A)) =
      fun u : ℝ => A^n * NormedSpace.exp (u • A) from funext ih]
    rw [((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).const_mul (A^n)).deriv,pow_succ,
      Matrix.mul_assoc]

/-- Uniform remainder for the unitary propagator at unit time. -/
theorem taylor (ha : Aᴴ = -A) (p : ℕ) :
    ‖NormedSpace.exp A - ∑ j ∈ Finset.range p, ((1/(j.factorial:ℝ):ℝ):ℂ) • A^j‖ ≤
      ‖A‖^p / (p.factorial:ℝ) := by
  have hh := pf_taylor_before_norm_bound _ (trotter_exp_contDiff A) p 1 (‖A‖^p)
    (by positivity) (fun u _ => by
      rw [derivative]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _)
        (l2_norm_unitary_le_one (general_trotter_exp_unitary A u ha))).trans ?_
      induction p with
      | zero => rw [pow_zero,pow_zero]; exact l2_norm_one_le
      | succ k ih =>
        rw [pow_succ,pow_succ]
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right ih (norm_nonneg _)))
  have hs (x : ℝ) (M : Matrix I I ℂ) : x • M = (x:ℂ) • M :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) x M
  simp only [one_smul,pfTaylorBefore,trotter_exp_jets,abs_one,one_pow,mul_one] at hh
  simpa only [hs] using hh

theorem linear (ha : Aᴴ = -A) : ‖NormedSpace.exp A - 1‖ ≤ ‖A‖ := by
  simpa [Nat.factorial] using taylor ha 1

theorem quadratic (ha : Aᴴ = -A) :
    ‖NormedSpace.exp A - (1+A)‖ ≤ ‖A‖^2/2 := by
  simpa [Finset.sum_range_succ,Nat.factorial] using taylor ha 2

theorem cubic (ha : Aᴴ = -A) :
    ‖NormedSpace.exp A - (1+A+(1/2:ℂ) • A^2)‖ ≤ ‖A‖^3/6 := by
  have h := taylor ha 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

end Qatlib.Papers.LindbladSim16.MainResults.Star
