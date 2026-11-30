/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Block
public import Qatlib.Papers.GateEffSim12.MainResults.SourceModel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Trace distance of recursive measurement records

For [BerryCleveGharibian2013], Eqs. (41)–(44), a recorded outcome carries its
unnormalized target density matrix. The full record has these matrices as
diagonal blocks. Its trace norm error equals the sum of the block errors and
controls both the outcome law and the weighted error of normalized conditional
states. The latter estimate uses the factor two from Eq. (44).

The results apply to finite records, including zero-weight branches. The
normalization is the sum of all singular values.

Paper: [arXiv:1211.4637v2](https://arxiv.org/abs/1211.4637v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GateEffSim12.MeasureError.RecordDistance

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GateEffSim12.MainResults.SourceModel (averageTraceDistance)
open scoped ComplexOrder Matrix MatrixOrder

variable {Ω : Type} [Fintype Ω] {W : ℕ}

/-- The trace norm of a finite block diagonal matrix adds over its blocks. The positive
square root of its Gram matrix is assembled from the positive block square roots. -/
private lemma traceNorm_blockDiagonal [DecidableEq Ω] (A : Ω → Operator W) :
    (Matrix.blockDiagonal A).traceNorm = ∑ b, (A b).traceNorm := by
  let S : Ω → Operator W := fun b => CFC.sqrt ((A b)ᴴ * A b)
  have hs (b : Ω) : S b * S b = (A b)ᴴ * A b :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hpos : 0 ≤ Matrix.blockDiagonal S := by
    let R : Ω → Operator W := fun b => CFC.sqrt (S b)
    have hR (b : Ω) : (R b)ᴴ * R b = S b := by
      have hr : (R b)ᴴ = R b :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (S b))).1.eq
      rw [hr]
      exact CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
    have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.blockDiagonal R)
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul] at h
    have he : (fun b => (R b)ᴴ * R b) = S := funext hR
    exact Matrix.nonneg_iff_posSemidef.mpr (he ▸ h)
  have hsqrt :
      CFC.sqrt ((Matrix.blockDiagonal A)ᴴ * Matrix.blockDiagonal A) =
        Matrix.blockDiagonal S := by
    apply CFC.sqrt_unique
    · rw [← Matrix.blockDiagonal_mul, Matrix.blockDiagonal_conjTranspose,
        ← Matrix.blockDiagonal_mul]
      exact congrArg Matrix.blockDiagonal (funext hs)
    · exact hpos
  have ht : (Matrix.blockDiagonal S).trace = ∑ b, (S b).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply_eq]
    exact Finset.sum_comm
  simp only [Matrix.traceNorm, hsqrt, ht]
  change Complex.reCLM (∑ b, (S b).trace) = ∑ b, Complex.reCLM ((S b).trace)
  rw [map_sum]

/-- The trace norm of the difference of the two full classical–quantum records equals
the branchwise average trace distance in Eq. (43). -/
theorem traceNorm_record_sub_eq_average [DecidableEq Ω]
    (pu pc : Ω → ℝ) (ρu ρc : Ω → Operator W) :
    (Matrix.blockDiagonal (fun b => pu b • ρu b) -
      Matrix.blockDiagonal (fun b => pc b • ρc b)).traceNorm =
        averageTraceDistance Ω W pu pc ρu ρc := by
  simp only [← Matrix.blockDiagonal_sub, traceNorm_blockDiagonal, averageTraceDistance,
    Pi.sub_apply]

/-- Taking the trace of each branch controls the ℓ¹ distance between the outcome laws
by the average trace distance in Eq. (43). -/
theorem outcome_l1_le_average (pu pc : Ω → ℝ) (ρu ρc : Ω → Operator W)
    (hu : ∀ b, IsDensityOperator (ρu b)) (hc : ∀ b, IsDensityOperator (ρc b)) :
    ∑ b, |pu b - pc b| ≤ averageTraceDistance Ω W pu pc ρu ρc := by
  unfold averageTraceDistance
  apply Finset.sum_le_sum
  intro b _
  have ht : (pu b • ρu b - pc b • ρc b).trace = RCLike.ofReal (K := ℂ) (pu b - pc b) := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, (hu b).2, (hc b).2]
    simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using
      (RCLike.ofReal_sub (K := ℂ) (pu b) (pc b)).symm
  simpa only [ht, RCLike.norm_ofReal] using
    Matrix.abs_trace_le_traceNorm (pu b • ρu b - pc b • ρc b)

/-- The compressed-probability-weighted conditional-state distance in Eq. (41) is at most
twice the average trace distance. The constant in Eq. (44) is uniform in the outcome law
and target dimension. -/
theorem weighted_conditional_le_twice_average (pu pc : Ω → ℝ)
    (ρu ρc : Ω → Operator W) (hu : ∀ b, IsDensityOperator (ρu b))
    (hc : ∀ b, IsDensityOperator (ρc b)) :
    ∑ b, pc b * (ρu b - ρc b).traceNorm ≤
      2 * averageTraceDistance Ω W pu pc ρu ρc := by
  have h := outcome_l1_le_average pu pc ρu ρc hu hc
  calc
    _ ≤ (∑ b, |pu b - pc b|) + averageTraceDistance Ω W pu pc ρu ρc := by
      unfold averageTraceDistance
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      have hn : (ρu b).traceNorm = 1 := by
        apply Complex.ofReal_injective
        exact ((hu b).1.traceNorm_eq_trace.trans (hu b).2).trans Complex.ofReal_one.symm
      have hscale (s : ℝ) (Z : Operator W) : (s • Z).traceNorm = |s| * Z.traceNorm := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.traceNorm_smul, RCLike.norm_ofReal]
      have hsplit : pc b • (ρu b - ρc b) =
          (pc b - pu b) • ρu b + (pu b • ρu b - pc b • ρc b) := by
        simp only [smul_sub, sub_smul]
        abel
      have htri := Matrix.traceNorm_add_le ((pc b - pu b) • ρu b)
        (pu b • ρu b - pc b • ρc b)
      rw [← hsplit] at htri
      simp only [hscale, hn, mul_one, abs_sub_comm (pc b) (pu b)] at htri
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Matrix.traceNorm_nonneg _)).trans htri
    _ ≤ _ := by linarith

end Qatlib.Papers.GateEffSim12.MeasureError.RecordDistance
