module

import Qatlib.Concepts.DensityImagFlow.ProjectiveMaps.DirectionalTargetPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace QatlibTests.NormalizedTargetRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
open Matrix
open scoped BigOperators ComplexOrder

/-- The physical Kraus instrument's true success flag is compared with a
single target matrix, on the original input and its finite reference. -/
theorem coarse_kraus_actual_branch
    (l m r : ℕ) {Label : Type} [Fintype Label] (family : Label → Operator (l + m))
    (hComplete : (∑ k, (family k)ᴴ * family k) = 1) (keep : Label → Bool)
    (K : Matrix (Fin (l + m)) (Fin (l + m)) ℂ)
    (X Y : Matrix (Fin r × Fin (l + m)) (Fin r × Fin (l + m)) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := (Instrument.ofKraus family hComplete).coarsen keep
    let A := ChannelAmplification (I.branch true) r X
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    Matrix.traceNorm (ChannelAmplification (I.branch true) r Y - B) ≤ ε →
    p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
      (η / 2 + ε < q →
        q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + ε) / max p q) := by
  intro I A B p q hraw
  have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  simpa only [htrX, Complex.one_re] using
    normalized_target_precision (I.branch true) (conjBranch K) (I.cp true)
      (I.tni true) (completelyPositive_conjBranch K) X Y hX hY htrace η ε hprep hraw

/-- Promoting actual fine Kraus outcomes preserves the nominal success
map as a summand. The amplification of the promoted flag determines the
gain budget, including on a target-dark reference input. -/
theorem promoted_kraus_flags_directional_target_precision {d e r : ℕ}
    {Label : Type} [Fintype Label] (family : Label → Matrix (Fin e) (Fin d) ℂ)
    (hComplete : (∑ k, (family k)ᴴ * family k) = 1)
    (nominal actual : Label → Bool)
    (hkeep : ∀ k, nominal k = true → actual k = true)
    (target : Matrix (Fin e) (Fin d) ℂ)
    (hTarget : ((Instrument.ofKraus family hComplete).coarsen nominal).branch true =
      conjBranch target)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrX : Matrix.trace X = 1) (htrY : Matrix.trace Y = 1)
    (η : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let I := Instrument.ofKraus family hComplete
    let S := (I.coarsen actual).branch true
    let C := ChannelAmplification S r Y
    let A := ChannelAmplification S r X
    let B := ChannelAmplification (conjBranch target) r Y
    let Extra := (I.coarsen (fun k => actual k && !nominal k)).branch true
    let E := ChannelAmplification Extra r Y
    let gain := (Matrix.trace E).re
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    C - B = E ∧
      ChannelAmplification ((I.coarsen nominal).branch false) r Y -
        ChannelAmplification ((I.coarsen actual).branch false) r Y = E ∧
      E.PosSemidef ∧ p ≤ 1 ∧
      q - η / 2 ≤ p ∧ p ≤ q + (η / 2 + gain) ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + gain) ∧
      (η / 2 < q → 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ (η / 2 + gain) / (q + gain)) := by
  intro I S C A B Extra E gain p q
  let J := I.coarsen actual
  let P := I.coarsen (fun k => actual k && !nominal k)
  have hFlags := coarse_flags_add_promoted I nominal actual hkeep
  have hSum : S = conjBranch target + Extra := hFlags.1.trans
    (congrArg (fun T => T + Extra) hTarget)
  have hAmp : C = B + E := by
    change ChannelAmplification S r Y = _
    rw [hSum]
    exact Matrix.ext fun i j => rfl
  have hDiff : C - B = E := by rw [hAmp, add_sub_cancel_left]
  have hFailAdd : ChannelAmplification ((I.coarsen nominal).branch false) r Y =
      ChannelAmplification ((I.coarsen actual).branch false) r Y + E := by
    rw [hFlags.2]
    exact Matrix.ext fun i j => rfl
  have hFail : ChannelAmplification ((I.coarsen nominal).branch false) r Y -
      ChannelAmplification ((I.coarsen actual).branch false) r Y = E := by
    rw [hFailAdd, add_sub_cancel_left]
  have hE : E.PosSemidef := P.cp true r Y hY
  have hNorm : Matrix.traceNorm (C - B) = gain := by
    rw [hDiff]
    exact posSemidef_traceNorm_eq_re hE
  have htraceDiff : (Matrix.trace C).re - (Matrix.trace B).re = gain := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, hDiff]
  have hGain : 0 ≤ gain := (RCLike.nonneg_iff.mp hE.trace_nonneg).1
  have hTrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [htrX, htrY]
  have hPlus :
      Matrix.traceNorm (C - B) + ((Matrix.trace C).re - (Matrix.trace B).re) ≤ 2 * gain := by
    rw [hNorm, htraceDiff]
    linarith
  have hMinus :
      Matrix.traceNorm (C - B) - ((Matrix.trace C).re - (Matrix.trace B).re) ≤ 2 * (0 : ℝ) := by
    rw [hNorm, htraceDiff, sub_self, mul_zero]
  obtain ⟨hcap, hlo, hhi, hz, _, hcond⟩ :=
    normalized_target_directional_precision S (conjBranch target) (J.cp true) (J.tni true)
      (completelyPositive_conjBranch _) X Y hX hY hTrace η gain 0 hprep hPlus hMinus
  refine ⟨hDiff, hFail, hE, ?_, ?_, hhi, hz, ?_⟩
  · simpa only [htrX, Complex.one_re] using hcap
  · simpa only [add_zero] using hlo
  · intro hgap
    have hc := hcond (by simpa only [add_zero] using hgap)
    have hm : η / 2 ≤ η / 2 + gain := by linarith only [hGain]
    have heq : η / 2 + gain - η / 2 = gain := by ring
    simpa only [add_zero, max_eq_left hm, heq, max_eq_right hGain] using hc

end QatlibTests.NormalizedTargetRegression
