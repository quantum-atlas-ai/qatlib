/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.DensityImagFlow.ProjectiveMaps.NormalizedTargetPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional precision for a measured success flag

The positive and negative trace masses of a raw calibration residual
supply different guarantees. In particular only the negative residual
enters the threshold for a positive physical success mass.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DensityImagFlow.ProjectiveMaps

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

private theorem directional_conditioned_envelope {p q x y G H δ : ℝ}
    (hp : 0 < p) (hH : 0 ≤ H) (hG : 0 ≤ G) (hgap : H < q)
    (hx : x ≤ G) (hy : y ≤ H) (hmass : p = q + x - y)
    (hgain : q ≤ p → δ ≤ x / p) (hloss : p ≤ q → δ ≤ y / q) :
    δ ≤ max G H / (q + max 0 (G - H)) := by
  have hq : 0 < q := hH.trans_lt hgap
  rcases le_total H G with hHG | hGH
  · have hden : 0 < q + (G - H) := add_pos_of_pos_of_nonneg hq (sub_nonneg.mpr hHG)
    rw [max_eq_left hHG, max_eq_right (sub_nonneg.mpr hHG)]
    rcases le_total q p with hpq | hpq
    · apply (hgain hpq).trans
      apply (div_le_div_iff₀ hp hden).2
      rw [hmass]
      have ha := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hgap.le)
      have hb := mul_nonneg hG (sub_nonneg.mpr hy)
      nlinarith only [ha, hb]
    · apply ((hloss hpq).trans (div_le_div_of_nonneg_right hy hq.le)).trans
      apply (div_le_div_iff₀ hq hden).2
      have ha := mul_nonneg (sub_nonneg.mpr hHG) (sub_nonneg.mpr hgap.le)
      nlinarith only [ha]
  · rw [max_eq_right hGH, max_eq_left (sub_nonpos.mpr hGH), add_zero]
    rcases le_total q p with hpq | hpq
    · apply (hgain hpq).trans
      apply (div_le_div_iff₀ hp hq).2
      exact (mul_le_mul_of_nonneg_right (hx.trans hGH) hq.le).trans
        (mul_le_mul_of_nonneg_left hpq hH)
    · exact (hloss hpq).trans (div_le_div_of_nonneg_right hy hq.le)

/-- Separate signed raw calibration bounds give a directional mass
interval, the zero-target bound, and conditioned error bounds for the
actual reference-assisted success flag. The loss budget alone gates
positive success, and the last bound does not require measuring its mass. -/
public theorem normalized_target_directional_precision {d e r : ℕ}
    (S M : Operator d →ₗ[ℂ] Operator e)
    (hS : CompletelyPositive S) (htni : TraceNonIncreasing S) (hM : CompletelyPositive M)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : (Matrix.trace X).re = (Matrix.trace Y).re)
    (η gain loss : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η)
    (hgain :
      let C := ChannelAmplification S r Y
      let B := ChannelAmplification M r Y
      Matrix.traceNorm (C - B) + ((Matrix.trace C).re - (Matrix.trace B).re) ≤ 2 * gain)
    (hloss :
      let C := ChannelAmplification S r Y
      let B := ChannelAmplification M r Y
      Matrix.traceNorm (C - B) - ((Matrix.trace C).re - (Matrix.trace B).re) ≤ 2 * loss) :
    let A := ChannelAmplification S r X
    let B := ChannelAmplification M r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let G := η / 2 + gain
    let H := η / 2 + loss
    let δ := Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
    p ≤ (Matrix.trace X).re ∧ q - H ≤ p ∧ p ≤ q + G ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ G) ∧
      (0 < p → 0 < q → (q ≤ p → δ ≤ G / p) ∧ (p ≤ q → δ ≤ H / q)) ∧
      (H < q → 0 < p ∧ δ ≤ max G H / (q + max 0 (G - H))) := by
  intro A B p q G H δ
  let C := ChannelAmplification S r Y
  let u := (Matrix.trace C).re
  change Matrix.traceNorm (C - B) + (u - q) ≤ 2 * gain at hgain
  change Matrix.traceNorm (C - B) - (u - q) ≤ 2 * loss at hloss
  have hA : A.PosSemidef := hS r X hX
  have hB : B.PosSemidef := hM r Y hY
  have traceDiff (V W : Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ) :
      |(Matrix.trace V).re - (Matrix.trace W).re| ≤ Matrix.traceNorm (V - W) := by
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hAC : Matrix.traceNorm (A - C) + |p - u| ≤ η :=
    (amplification_preparation_budget S hS htni X Y hX hY htrace).trans hprep
  have hAB : |p - q| ≤ Matrix.traceNorm (A - B) := traceDiff A B
  have htri : Matrix.traceNorm (A - B) ≤ Matrix.traceNorm (A - C) + Matrix.traceNorm (C - B) := by
    rw [show A - B = (A - C) + (C - B) by abel]
    exact Matrix.traceNorm_add_le _ _
  let x := (Matrix.traceNorm (A - B) + (p - q)) / 2
  let y := (Matrix.traceNorm (A - B) - (p - q)) / 2
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    linarith only [(abs_le.mp hAB).1]
  have hy0 : 0 ≤ y := by
    dsimp only [y]
    linarith only [(abs_le.mp hAB).2]
  have hx : x ≤ G := by
    dsimp only [x, G]
    linarith only [htri, hAC, hgain, le_abs_self (p - u)]
  have hy : y ≤ H := by
    dsimp only [y, H]
    linarith only [htri, hAC, hloss, neg_le_abs (p - u)]
  have hmass : p = q + x - y := by dsimp only [x, y]; ring
  have hlow : q - H ≤ p := by linarith only [hmass, hx0, hy]
  have hhigh : p ≤ q + G := by linarith only [hmass, hy0, hx]
  have hcond (hp : 0 < p) (hq : 0 < q) :
      (q ≤ p → δ ≤ x / p) ∧ (p ≤ q → δ ≤ y / q) := by
    have hnorm := normalized_positive_branch_distance (Fin r × Fin e) A B hA hB hp hq
    change Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) ≤
      (Matrix.traceNorm (A - B) + |p - q|) / max p q at hnorm
    constructor
    · intro hqp
      rw [abs_of_nonneg (sub_nonneg.mpr hqp), max_eq_left hqp] at hnorm
      calc
        δ ≤ ((Matrix.traceNorm (A - B) + (p - q)) / p) / 2 := by
          dsimp only [δ]
          linarith only [hnorm]
        _ = x / p := by dsimp only [x]; ring
    · intro hpq
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), max_eq_right hpq] at hnorm
      have hh : Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) ≤
          (Matrix.traceNorm (A - B) - (p - q)) / q := by
        simpa only [sub_eq_add_neg] using hnorm
      calc
        δ ≤ ((Matrix.traceNorm (A - B) - (p - q)) / q) / 2 := by
          dsimp only [δ]
          linarith only [hh]
        _ = y / q := by dsimp only [y]; ring
  refine ⟨amplification_trace_nonincreasing S htni X hX, hlow, hhigh, ?_, ?_, ?_⟩
  · intro hz
    have him : (Matrix.trace B).im = 0 := (RCLike.nonneg_iff.mp hB.trace_nonneg).2
    have hz' : Matrix.trace B = 0 := Complex.ext hz him
    have hzero : B = 0 := hB.trace_eq_zero_iff.mp hz'
    exact ⟨hzero, by simp [normalizedPositiveBranch, hzero], by simpa only [hz, zero_add] using hhigh⟩
  · intro hp hq
    exact ⟨fun h => ((hcond hp hq).1 h).trans (div_le_div_of_nonneg_right hx hp.le),
      fun h => ((hcond hp hq).2 h).trans (div_le_div_of_nonneg_right hy hq.le)⟩
  · intro hgap
    have hp : 0 < p := (sub_pos.mpr hgap).trans_le hlow
    have hH : 0 ≤ H := hy0.trans hy
    have hq : 0 < q := hH.trans_lt hgap
    exact ⟨hp, directional_conditioned_envelope hp hH (hx0.trans hx) hgap hx hy hmass
      (hcond hp hq).1 (hcond hp hq).2⟩

/-- Promoting fine outcomes transfers exactly their coarse CP map
from the failure flag to the success flag of the physical instrument. -/
public theorem coarse_flags_add_promoted {O : Type} [Fintype O] {d e : ℕ}
    (I : Instrument O d e) (nominal actual : O → Bool)
    (hkeep : ∀ k, nominal k = true → actual k = true) :
    let E := (I.coarsen (fun k => actual k && !nominal k)).branch true
    (I.coarsen actual).branch true = (I.coarsen nominal).branch true + E ∧
      (I.coarsen nominal).branch false = (I.coarsen actual).branch false + E := by
  dsimp only [Instrument.coarsen]
  constructor <;> simp only [Finset.sum_filter] <;> rw [← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro k _
  all_goals
    by_cases hn : nominal k = true
    · simp [hn, hkeep k hn]
    · have hNominal := Bool.eq_false_of_not_eq_true hn
      by_cases ha : actual k = true
      · simp [hNominal, ha]
      · simp [hNominal, Bool.eq_false_of_not_eq_true ha]

end Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
