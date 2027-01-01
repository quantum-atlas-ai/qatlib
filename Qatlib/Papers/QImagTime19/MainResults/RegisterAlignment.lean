/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FixedPurification
public import Qatlib.Papers.QImagTime19.MainResults.LocalSupport
public import Qatlib.Papers.QImagTime19.MainResults.Theorem1.GlobalApproximation

@[expose] public section

/-!
# The fixed-register estimate in QITE coordinates

Use the trace norm as defined in the source model. A unitary on the
chosen register D can align states whose marginals on E are close.
In the application to arXiv:1901.07653v3, Equation (31), the update
acts on the neighborhood of the local term. Thus the marginal being
tested retains the complement of that neighborhood.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment

open Matrix
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport

universe u v
variable {ι E : Type u} {D : Type v} [Fintype ι] [Fintype E] [Fintype D]

/-- The eigenvalue formula in the source model agrees with the trace
norm used by the purification and trace-distance inequalities. -/
theorem same_norm [DecidableEq E] (A : Matrix E E ℂ) :
    MainResults.traceNorm A = Matrix.traceNorm A := by
  rw [Matrix.traceNorm_eq_sum_singularValues]
  rfl

/-- Trace of the cross Gram in the specified coordinates. -/
theorem inner_trace (e : ι ≃ E × D) (ψ φ : State ι) :
    inner ℂ ψ φ = ((amplitude e ψ)ᴴ * amplitude e φ).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    amplitude, Matrix.of_apply, amp, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Unit norm gives trace one on the environment. -/
theorem trace_one (e : ι ≃ E × D) {ψ : State ι} (h : ‖ψ‖ = 1) :
    (reduced (amplitude e ψ)).trace = 1 := by
  rw [reduced, Matrix.trace_mul_comm, ← inner_trace, inner_self_eq_norm_sq_to_K, h]
  norm_num

variable [DecidableEq ι] [DecidableEq E] [DecidableEq D] [Nonempty ι]

/-- A fixed local unitary gives squared Euclidean error at most the
full trace distance on the untouched register. No ancillary extension
is charged or needed in the conclusion. -/
theorem align (e : ι ≃ E × D) {ψ φ : State ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ∃ U : Matrix ι ι ℂ, LocalUnitary e U ∧ U ∈ Matrix.unitaryGroup ι ℂ ∧
      ‖ψ - act U φ‖ ^ 2 ≤ traceDist (reduced (amplitude e ψ)) (reduced (amplitude e φ)) := by
  obtain ⟨V,hV⟩ := FixedPurification.align _ _ (trace_one e hψ) (trace_one e hφ)
  obtain ⟨hu,hl,ha⟩ := right_unitary e V.property
  refine ⟨_,hl,hu,?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), norm_act_unitary hu, hψ, hφ, inner_trace e, ha,
    traceDist, same_norm, reduced, reduced]
  rw [show RCLike.re (K := ℂ) = Complex.re from rfl]
  linarith

/-- Equation (31) on the physical state pair, with the stronger
coefficient one and the designated tensor factors. -/
theorem from_partial_trace (e : ι ≃ E × D) {ψ φ : State ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {δ : ℝ}
    (hd : traceDist (partialTraceRight ((pureDensity ψ).submatrix e.symm e.symm))
      (partialTraceRight ((pureDensity φ).submatrix e.symm e.symm)) ≤ δ) :
    ∃ U : Matrix ι ι ℂ, LocalUnitary e U ∧ U ∈ Matrix.unitaryGroup ι ℂ ∧
      ‖ψ - act U φ‖ ≤ Real.sqrt δ := by
  obtain ⟨U,hl,hu,he⟩ := align e hψ hφ
  rw [reduced_eq, reduced_eq] at he
  exact ⟨U,hl,hu, Real.le_sqrt_of_sq_le (he.trans hd)⟩

end Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment
