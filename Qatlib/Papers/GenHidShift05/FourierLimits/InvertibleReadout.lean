/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier
public import Qatlib.Papers.AmpTransform14.TotientLimInf.TotientLimInfAmplification

@[expose] public section

/-!
# Asymptotic invertible-frequency yield

The exact square-domain success probability is the totient ratio.
The locked Landau lower-limit result gives the asymptotic lower bound
used in [ChildsVanDam2007HiddenShift], §2.
-/

set_option autoImplicit false
noncomputable section

open Filter

namespace Qatlib.Papers.GenHidShift05.FourierLimits.InvertibleReadout

/-- The explicit positive constant `exp(-γ)/2` certifies the reciprocal-double-log lower bound
for the exact success probability of the invertible-frequency readout. -/
theorem totient_ratio_eventually_lower :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-Real.eulerMascheroniConstant) / 2 / Real.log (Real.log (n : ℝ)) ≤
        (Nat.totient n : ℝ) / n := by
  have hlim :
      liminf (fun n : ℕ => (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ))
        atTop = Real.exp (-Real.eulerMascheroniConstant) :=
    Qatlib.Papers.AmpTransform14.TotientLimInf.AmplifiedQuantumTransforms2014.totientLimInf_answer
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hthree : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he : Real.exp 1 < (3 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hlog_gt : 1 < Real.log (n : ℝ) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity : (0 : ℝ) < n)]
      exact he.trans_le hthree
    exact Real.log_pos hlog_gt
  have hb : atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ => (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop,
      0 ≤ (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ)
    exact hlog.mono fun n hn => by positivity
  have hc : Real.exp (-Real.eulerMascheroniConstant) / 2 <
      liminf (fun n : ℕ => (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ))
        atTop := by
    rw [hlim]
    linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]
  filter_upwards [hlog, eventually_lt_of_lt_liminf hc hb] with n hn hbound
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ (Nat.totient n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ) := hbound.le
    _ = _ := by ring

open Qatlib.Foundations.PureStateMath (MeasureProb)
open Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier
  (output unitRelationEmbedding measure_unit_relation)

/-- The asymptotic success lower bound applies to the actual square-domain Fourier output,
uniformly in the hidden shift and the conditioned fibre. -/
theorem measure_unit_relation_eventually_lower :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (s t : ZMod n),
      Real.exp (-Real.eulerMascheroniConstant) / 2 / Real.log (Real.log (n : ℝ)) ≤
        MeasureProb (output (le_rfl : n ≤ n) s t) (Finset.univ.map (unitRelationEmbedding s)) := by
  filter_upwards [totient_ratio_eventually_lower] with n hn
  intro _ s t
  rw [measure_unit_relation]
  exact hn

end Qatlib.Papers.GenHidShift05.FourierLimits.InvertibleReadout
