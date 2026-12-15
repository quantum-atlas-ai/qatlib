/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.SieveLaw.SharpSelectiveStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Precision transport to an amplified normalized target

The success map acts on the system of the supplied joint input. Preparation
error and implementation error are budgeted separately before normalization.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DensityImagFlow.ProjectiveMaps

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

/-- A trace-nonincreasing system map remains trace-nonincreasing on positive
inputs with any finite, untouched reference. -/
public theorem amplification_trace_nonincreasing {d e r : ℕ}
    (S : Operator d →ₗ[ℂ] Operator e) (hS : TraceNonIncreasing S)
    (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) (hX : X.PosSemidef) :
    (Matrix.trace (ChannelAmplification S r X)).re ≤ (Matrix.trace X).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Complex.re_sum]
  apply Finset.sum_le_sum
  intro a _
  let B : Operator d := X.submatrix (fun i : Fin d => (a, i)) (fun i : Fin d => (a, i))
  have hB : B.PosSemidef := hX.submatrix (fun i : Fin d => (a, i))
  have h := hS hB
  change (∑ i : Fin e, (S B) i i).re ≤ (∑ i : Fin d, B i i).re at h
  change (∑ i : Fin e, ((S B) i i).re) ≤ ∑ i : Fin d, (B i i).re
  simpa only [Complex.re_sum] using h

/-- For equal-trace joint inputs, the successful raw output distance and
absolute change in success mass fit in one preparation-error budget. -/
public theorem amplification_preparation_budget {d e r : ℕ}
    (S : Operator d →ₗ[ℂ] Operator e)
    (hS : CompletelyPositive S) (htni : TraceNonIncreasing S)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : (Matrix.trace X).re = (Matrix.trace Y).re) :
    Matrix.traceNorm (ChannelAmplification S r X - ChannelAmplification S r Y) +
      |(Matrix.trace (ChannelAmplification S r X)).re -
        (Matrix.trace (ChannelAmplification S r Y)).re| ≤ Matrix.traceNorm (X - Y) := by
  let T : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ :=
    { toFun := ChannelAmplification S r
      map_add' := by
        intro A B
        ext x y
        exact congrArg (fun M : Operator e => M x.2 y.2)
          (S.map_add (fun i j => A (x.1, i) (y.1, j)) (fun i j => B (x.1, i) (y.1, j)))
      map_smul' := by
        intro c A
        ext x y
        exact congrArg (fun M : Operator e => M x.2 y.2)
          (S.map_smul c (fun i j => A (x.1, i) (y.1, j))) }
  have h := positive_tni_trace_zero_budget T (fun A hA => hS r A hA)
    (fun A hA => amplification_trace_nonincreasing S htni A hA)
    (X - Y) (hX.isHermitian.sub hY.isHermitian)
    (by rw [Matrix.trace_sub, Complex.sub_re, htrace, sub_self])
  change Matrix.traceNorm (ChannelAmplification S r (X - Y)) +
    |(Matrix.trace (ChannelAmplification S r (X - Y))).re| ≤ Matrix.traceNorm (X - Y) at h
  rw [Qatlib.Concepts.ReferenceError.DensityToRaw.amplification_sub,
    Matrix.trace_sub, Complex.sub_re] at h
  exact h

/-- For any finite reference, a CP/TNI implementation transports joint
preparation and raw implementation budgets to its actual success mass,
zero-target boundary, and conditioned half trace-norm error. -/
public theorem normalized_target_precision {d e r : ℕ}
    (S M : Operator d →ₗ[ℂ] Operator e)
    (hS : CompletelyPositive S) (htni : TraceNonIncreasing S) (hM : CompletelyPositive M)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : (Matrix.trace X).re = (Matrix.trace Y).re)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η)
    (himpl : Matrix.traceNorm (ChannelAmplification S r Y - ChannelAmplification M r Y) ≤ ε) :
    let A := ChannelAmplification S r X
    let B := ChannelAmplification M r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    p ≤ (Matrix.trace X).re ∧ |p - q| ≤ η / 2 + ε ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
      (η / 2 + ε < q →
        q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
          Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
            ≤ (η / 2 + ε) / max p q) := by
  let A := ChannelAmplification S r X
  let C := ChannelAmplification S r Y
  let B := ChannelAmplification M r Y
  let p := (Matrix.trace A).re
  let q := (Matrix.trace B).re
  let u := (Matrix.trace C).re
  change p ≤ (Matrix.trace X).re ∧ |p - q| ≤ η / 2 + ε ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
    (η / 2 + ε < q →
      q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + ε) / max p q)
  have hA : A.PosSemidef := hS r X hX
  have hB : B.PosSemidef := hM r Y hY
  have traceDiff (V W : Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ) :
      |(Matrix.trace V).re - (Matrix.trace W).re| ≤ Matrix.traceNorm (V - W) := by
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hAC : Matrix.traceNorm (A - C) + |p - u| ≤ η :=
    (amplification_preparation_budget S hS htni X Y hX hY htrace).trans hprep
  have hpu : |p - u| ≤ η / 2 := by
    have h := traceDiff A C
    change |p - u| ≤ Matrix.traceNorm (A - C) at h
    linarith only [h, hAC]
  have huq : |u - q| ≤ ε := (traceDiff C B).trans himpl
  have habs : |p - q| ≤ |p - u| + |u - q| := by
    rw [show p - q = (p - u) + (u - q) by ring]
    exact abs_add_le _ _
  have hmass := habs.trans (add_le_add hpu huq)
  refine ⟨amplification_trace_nonincreasing S htni X hX, hmass, ?_, ?_⟩
  · intro hzero
    have him : (Matrix.trace B).im = 0 := (RCLike.nonneg_iff.mp hB.trace_nonneg).2
    have hz : Matrix.trace B = 0 := Complex.ext hzero him
    have hraw := hB.trace_eq_zero_iff.mp hz
    exact ⟨hraw, by simp [normalizedPositiveBranch, hraw], by
      linarith only [hzero, (abs_le.mp hmass).2]⟩
  · intro hgap
    have hfloor : q - (η / 2 + ε) ≤ p := by linarith only [(abs_le.mp hmass).1]
    have hp : 0 < p := (sub_pos.mpr hgap).trans_le hfloor
    have hq : 0 < q := by
      have hη := (Matrix.traceNorm_nonneg (X - Y)).trans hprep
      have hε := (Matrix.traceNorm_nonneg (C - B)).trans himpl
      linarith only [hη, hε, hgap]
    have htri : Matrix.traceNorm (A - B) ≤ Matrix.traceNorm (A - C) + Matrix.traceNorm (C - B) := by
      rw [show A - B = (A - C) + (C - B) by abel]
      exact Matrix.traceNorm_add_le _ _
    have htotal : Matrix.traceNorm (A - B) + |p - q| ≤ η + 2 * ε :=
      calc
        _ ≤ (Matrix.traceNorm (A - C) + Matrix.traceNorm (C - B)) +
            (|p - u| + |u - q|) := add_le_add htri habs
        _ ≤ η + 2 * ε := by
          change Matrix.traceNorm (C - B) ≤ ε at himpl
          linarith only [hAC, himpl, huq]
    have hnorm := normalized_positive_branch_distance (Fin r × Fin e) A B hA hB hp hq
    change Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) ≤
      (Matrix.traceNorm (A - B) + |p - q|) / max p q at hnorm
    have hbound := hnorm.trans
      (div_le_div_of_nonneg_right htotal ((le_of_lt hq).trans (le_max_right p q)))
    refine ⟨hfloor, hp, ?_⟩
    calc
      _ ≤ ((η + 2 * ε) / max p q) / 2 := by linarith only [hbound]
      _ = (η / 2 + ε) / max p q := by ring

end Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
