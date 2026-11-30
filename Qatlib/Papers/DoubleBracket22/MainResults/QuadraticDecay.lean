/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DoubleBracket22.MainResults.HsDecay
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Quadratic remainder for a double-bracket rotation

Lemma 2, Eq. (26), and Corollary 3, Eq. (34), of [Gluza, *Double-bracket
quantum algorithms for diagonalization*](https://arxiv.org/pdf/2206.11772v4).
The pinned library supplies the first derivative. Here analyticity of the
exponential rotation yields a quadratic remainder, and the sign of the
derivative gives strict decrease for sufficiently small positive durations.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Filter Asymptotics
open scoped Matrix.Norms.Frobenius Topology
open Qatlib.Papers.DoubleBracket22.MainResults
open Qatlib.Papers.DoubleBracket22.MainResults.Model

namespace Qatlib.Papers.DoubleBracket22.MainResults

noncomputable section

variable {D : ℕ}

private def offDiagonalMap : Mat D →L[ℝ] Mat D :=
  ((LinearMap.id : Mat D →ₗ[ℝ] Mat D) -
    (Matrix.diagonalLinearMap (Fin D) ℝ ℂ).comp
      (Matrix.diagLinearMap (Fin D) ℝ ℂ)).toContinuousLinearMap

private def adjointMap : Mat D →L[ℝ] Mat D :=
  (show Mat D →ₗ[ℝ] Mat D from
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by
        simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply] }
  ).toContinuousLinearMap

private def traceRealMap : Mat D →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin D) ℝ ℂ).toContinuousLinearMap

private theorem rotationEnergy_analyticAt (W J : Mat D) :
    AnalyticAt ℝ (fun s : ℝ => hsNormSq (offDiag (rotation s W J))) 0 := by
  have hs : AnalyticAt ℝ (fun s : ℝ => s • W) 0 :=
    (analyticAt_id (z := (0 : ℝ))).smul analyticAt_const
  have hp : AnalyticAt ℝ (fun s : ℝ => NormedSpace.exp (s • W)) 0 :=
    AnalyticAt.comp (f := fun s : ℝ => s • W) (x := 0)
      (NormedSpace.exp_analytic (𝕂 := ℝ) ((0 : ℝ) • W)) hs
  have hn : AnalyticAt ℝ (fun s : ℝ => NormedSpace.exp (-(s • W))) 0 :=
    AnalyticAt.comp (f := fun s : ℝ => -(s • W)) (x := 0)
      (NormedSpace.exp_analytic (𝕂 := ℝ) (-((0 : ℝ) • W))) hs.neg
  have hrot : AnalyticAt ℝ (fun s : ℝ => rotation s W J) 0 :=
    (hp.mul (analyticAt_const (v := J))).mul hn
  have hoff : AnalyticAt ℝ (fun s : ℝ => offDiag (rotation s W J)) 0 :=
    (offDiagonalMap.analyticAt _).comp hrot
  have hadj : AnalyticAt ℝ (fun s : ℝ => (offDiag (rotation s W J))ᴴ) 0 :=
    (adjointMap.analyticAt _).comp hoff
  exact (traceRealMap.analyticAt _).comp (hadj.mul hoff)

private theorem analytic_linear_remainder {f : ℝ → ℝ} {a : ℝ}
    (hf : AnalyticAt ℝ f 0) (hd : HasDerivAt f a 0) :
    (fun s => f s - f 0 - s * a) =O[𝓝 (0 : ℝ)] (fun s => s ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  have hcoef (s : ℝ) : p 1 (fun _ => s) = s * a := by
    let L := (continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1)
    have hL : L 1 = a := hp.deriv.symm.trans hd.deriv
    change L s = s * a
    calc
      L s = L (s • (1 : ℝ)) := by simp
      _ = s * a := by rw [map_smul, hL, smul_eq_mul]
  have hpartial (s : ℝ) : p.partialSum 2 s = f 0 + s * a := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, hcoef]
  simpa only [zero_add, hpartial, sub_add_eq_sub_sub, Real.norm_eq_abs, sq_abs] using
    hp.isBigO_sub_partialSum_pow 2

/-- Equation (26) with a two-sided quadratic remainder at zero. -/
theorem lemma2_rotation_quadratic_remainder (ΔZ : Mat D → Mat D) (J : Mat D)
    (hJ : Jᴴ = J) (hΔ : (ΔZ J)ᴴ = ΔZ J) :
    (fun s : ℝ => hsNormSq (offDiag (rotation s (assocBracket ΔZ J) J)) -
      hsNormSq (offDiag J) - s * (-2 * hsInner (assocBracket ΔZ J) (canonicalBracket J)))
      =O[𝓝 (0 : ℝ)] (fun s => s ^ 2) := by
  simpa only [rotation, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one] using
    analytic_linear_remainder (rotationEnergy_analyticAt (assocBracket ΔZ J) J)
      (lemma2_pinchedNorm_hasDerivAt ΔZ J hJ hΔ)

private theorem diagonal_hermitian (J : Mat D) (hJ : Jᴴ = J) :
    (diagPart J)ᴴ = diagPart J := by
  rw [diagPart, Matrix.diagonal_conjTranspose]
  change diagPart Jᴴ = diagPart J
  rw [hJ]

/-- The canonical specialization is Eq. (34) at an arbitrary Hermitian step input. -/
theorem corollary3_canonical_quadratic_remainder (J : Mat D) (hJ : Jᴴ = J) :
    (fun s : ℝ => hsNormSq (offDiag (dbiStep diagPart J s)) -
      hsNormSq (offDiag J) - s * (-2 * hsNormSq (canonicalBracket J)))
      =O[𝓝 (0 : ℝ)] (fun s => s ^ 2) :=
  lemma2_rotation_quadratic_remainder diagPart J hJ (diagonal_hermitian J hJ)

/-- A strictly positive Hilbert–Schmidt pairing guarantees that every
sufficiently short positive rotation reduces off-diagonal energy. -/
theorem rotation_strict_descent (ΔZ : Mat D → Mat D) (J : Mat D)
    (hJ : Jᴴ = J) (hΔ : (ΔZ J)ᴴ = ΔZ J)
    (hpair : 0 < hsInner (assocBracket ΔZ J) (canonicalBracket J)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      hsNormSq (offDiag (rotation s (assocBracket ΔZ J) J)) < hsNormSq (offDiag J) := by
  have hnegative : -2 * hsInner (assocBracket ΔZ J) (canonicalBracket J) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) hpair
  have htend := (lemma2_pinchedNorm_hasDerivAt ΔZ J hJ hΔ).tendsto_slope_zero_right
  filter_upwards [htend.eventually (gt_mem_nhds hnegative), self_mem_nhdsWithin] with s hs hpos
  have hzero : rotation 0 (assocBracket ΔZ J) J = J := by
    simp [rotation, NormedSpace.exp_zero]
  rw [zero_add, hzero, smul_eq_mul] at hs
  exact sub_neg.mp (neg_of_mul_neg_right hs (inv_nonneg.mpr hpos.le))

end
end Qatlib.Papers.DoubleBracket22.MainResults
