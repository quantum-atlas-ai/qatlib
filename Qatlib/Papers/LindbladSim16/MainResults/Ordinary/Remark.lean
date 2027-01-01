/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Universal

@[expose] public section

/-!
# The polynomial-input conclusion of Remark 3 with regular domain specified
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)

variable {D n m q b h k : ℕ}

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Native (Realized factor)

variable {s t τ ε : ℝ}

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)

theorem regular (ht : 1 ≤ τ) (he : 0 < ε) (hu : ε ≤ 2)
    (hx : 1 < Real.log (τ/ε)) :
    factor (scale τ) (accuracy ε) ≤ 16*factor τ ε := by
  let L := Real.log (τ/ε)
  have hp := zero_lt_one.trans_le ht
  have hs : scale τ = τ := max_eq_right ht
  have hl : Real.log (τ/accuracy ε) = L + 3*Real.log 2 := by
    rw [accuracy,min_eq_left hu,show τ/(ε/8) = τ/ε*2^3 by ring,
      Real.log_mul (div_pos hp he).ne' (by positivity),Real.log_pow,Nat.cast_ofNat]
  have hL : 1 < L := hx
  have ha : L ≤ L + 3*Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hb : L + 3*Real.log 2 ≤ 4*L := by linarith only [hL,Real.log_two_lt_d9]
  rw [hs,factor,factor,hl]
  have hc := pow_le_pow_left₀ ((zero_lt_one.trans hL).le.trans ha) hb 2
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc hp.le)
    (Real.log_pos hL) (Real.log_le_log (zero_lt_one.trans hL) ha)).trans_eq ?_
  unfold L
  ring

include hp

/-- For normalized time at least one and log of the time-precision
ratio greater than one, the original logarithmic factor suffices with
an explicit polynomial in n, m and q. Arbitrary positive tolerances,
including those at least two, are allowed. -/
theorem remark (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*L.scale)
    (hx : 1 < Real.log (t*L.scale/ε)) :
    ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        16*(price n m q:ℝ)*factor (t*L.scale) ε ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  rcases le_total ε 2 with hu | hu
  · exact (universal L d hp ht he).mono
      ((mul_le_mul_of_nonneg_left (regular hs he hu hx) (Nat.cast_nonneg _)).trans_eq (by ring))
  · have hg : 0 ≤ factor (t*L.scale) ε :=
      (mul_nonneg (zero_le_one.trans hs) (zero_lt_one.trans hx).le).trans
        (Native.factor_lower (zero_le_one.trans hs) hx)
    exact achieves (identity d) (by rw [Nat.cast_zero]; positivity) (vacuous L ht hu)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
