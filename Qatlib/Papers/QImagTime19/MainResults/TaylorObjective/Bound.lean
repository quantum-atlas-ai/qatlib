/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Acquire
public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Trace-norm stability of the cross matrix from two approximate inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorObjective

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {M K ρ σ X Y : Matrix I I ℂ} {U : Matrix.unitaryGroup I ℂ} {δ : ℝ} {l : ℕ}

theorem true_norm {N : ℕ} (S : Finset (Fin N)) {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) :
    (marginal S ψ).traceNorm = 1 := by
  have hp : (marginal S ψ).PosSemidef := by
    rw [marginal_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have ht : (marginal S ψ).trace = 1 := by
    rw [marginal_eq]
    exact RegisterAlignment.trace_one _ hψ
  have hh := congrArg Complex.re hp.traceNorm_eq_trace
  simpa [ht] using hh

omit [Nonempty I] in
private theorem multiply (X Y : Matrix I I ℂ) :
    (X * Yᴴ).traceNorm ≤ X.traceNorm * ‖Y‖ := by
  exact (Matrix.traceNorm_mul_le_traceNorm_opNorm X Yᴴ).trans_eq
    (by rw [Matrix.l2_opNorm_conjTranspose])

omit [Nonempty I] in
/-- The computed marginal is allowed to have negative eigenvalues. -/
theorem bound (hs : σ.traceNorm = 1) (hM : ‖M‖ ≤ 2)
    (hρ : traceDist ρ σ ≤ 2*δ) (hK : ‖M-K‖ ≤ δ) (hd : δ ≤ 1) :
    (σ * Mᴴ).traceNorm ≤ 2 ∧ (ρ*Kᴴ - σ*Mᴴ).traceNorm ≤ 7*δ := by
  have hδ := (norm_nonneg _).trans hK
  have hk : ‖K‖ ≤ 3 := by linarith only [hM,hd,hK,norm_sub_norm_le K M,norm_sub_rev K M]
  rw [traceDist,RegisterAlignment.same_norm] at hρ
  have he : ρ*Kᴴ - σ*Mᴴ = (ρ-σ)*Kᴴ + σ*(K-M)ᴴ := by
    rw [Matrix.sub_mul,Matrix.conjTranspose_sub,Matrix.mul_sub,sub_add_sub_cancel]
  refine ⟨(multiply σ M).trans (by rwa [hs,one_mul]),?_⟩
  rw [he]
  have h₁ := (multiply (ρ-σ) K).trans (mul_le_mul hρ hk (norm_nonneg _) (by positivity))
  have h₂ := multiply σ (K-M)
  rw [hs,one_mul,norm_sub_rev] at h₂
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  linarith only [h₁,h₂,hK]

end Qatlib.Papers.QImagTime19.MainResults.TaylorObjective
