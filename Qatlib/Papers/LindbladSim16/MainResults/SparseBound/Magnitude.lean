/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Access

@[expose] public section

/-!
# A query's available magnitude across hidden locations

The two input columns are isometric. Hence the total squared spectral
norm of their disjoint addressed parts is at most two, uniformly over
the size and layout of the workspace.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

variable {H : Type} [Fintype H] [DecidableEq H]

namespace Access

variable (Q : Access m H)

theorem parts_sum (V : Matrix H (Fin 2) ℂ) (x : H) (i : Fin 2) :
    (∑ j, Complex.normSq (Q.part j V x i)) ≤ Complex.normSq (V x i) := by
  cases hx : Q.label x with
  | none => simp [part,hx,Complex.normSq_nonneg]
  | some a =>
    rw [Finset.sum_eq_single a]
    · simp [part,hx]
    · intro j _ hj
      simp [part,hx,Ne.symm hj]
    · simp

theorem energy {V : Matrix H (Fin 2) ℂ} (hv : IsIsometry V) :
    (∑ j, ‖Q.part j V‖^2) ≤ 2 := by
  calc
    _ ≤ ∑ j, spectralFrobenius (Q.part j V)^2 := by
      exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (spectral_operator_norm_le_frobenius _) _
    _ ≤ spectralFrobenius V^2 := by
      simp only [spectralFrobenius_sq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => Q.parts_sum V x i
    _ = 2 := by
      rw [spectralFrobenius_sq_trace,show Vᴴ * V = 1 from hv]
      norm_num [Matrix.trace]

theorem magnitude {V : Matrix H (Fin 2) ℂ} (hv : IsIsometry V) :
    (∑ j, ‖Q.part j V‖) ≤ Real.sqrt (2*m) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun j => ‖Q.part j V‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hc
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),mul_comm (2:ℝ)]
  exact hc.trans (mul_le_mul_of_nonneg_left (Q.energy hv) (Nat.cast_nonneg _))

end Access

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
