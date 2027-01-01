/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Check
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The zero check preserves relative-error success
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Basic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {ε : ℝ}

theorem final_large (e : 0 < ε) (u : ε ≤ 1) (s : ℕ) :
    2 * 2^s ≤ basicApproxCountFinalM ε s := by
  unfold basicApproxCountFinalM
  have h : 2 ≤ 20*pi^2/ε := by
    rw [le_div_iff₀ e]
    nlinarith only [u,Real.pi_gt_three]
  have hd := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^s)).trans (Nat.le_ceil _)
  exact_mod_cast hd

theorem final_valid (e : 0 < ε) (u : ε ≤ 1) (ω : History N) :
    2 ≤ basicApproxCountFinalM ε (basicApproxCountStop N ω) := by
  apply le_trans _ (final_large e u _)
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- Probability that the algorithm's integer answer is within εt.
The new direct return is the integer 0, even at tolerance 1. -/
def conditional (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (ω : History N) : ℝ :=
  (if (S.card:ℝ) ≤ ε*S.card then 1 - pass hN S ω else 0) +
    pass hN S ω * basicApproxCountFinalGood hN S ε ω (final_valid e u ω)

def successRate (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :=
  (doubling hN S).expect (conditional hN S e u)

theorem earlier_zero (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) :
    successRate hN ∅ e u = 1 := by
  refine fixed_on_support _ fun ω hω => ?_
  simp [conditional,pass_empty hN ω hω]

theorem conditional_bound (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε)
    (u : ε ≤ 1) (ω : History N) :
    pass hN S ω * basicApproxCountFinalGood hN S ε ω (final_valid e u ω) ≤
      conditional hN S e u ω := by
  unfold conditional
  apply le_add_of_nonneg_left
  split
  · exact sub_nonneg.mpr (pass_range hN S ω).2
  · exact le_rfl

theorem valid_probability (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε)
    (u : ε ≤ 1) (ω : History N) : 0 ≤ conditional hN S e u ω := by
  apply le_trans _ (conditional_bound hN S e u ω)
  exact mul_nonneg (pass_range hN S ω).1
    (sum_nonneg fun i _ => (basicApproxCountFinalLaw hN S ε ω (final_valid e u ω)).nonneg i)

theorem guarded_success (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) :
    2/3 < successRate hN S e u := by
  obtain ⟨θ,hθ,_,ha,hb,hc⟩ := basicApproxCount_angle hN S ht
  obtain ⟨n,hn,hu,hs⟩ := basicApproxCount_threshold N hN θ hθ hb
  have hz : 24/25 ≤ chance (doubling hN S) (prefixZero N n) := by
    rcases hs with h|h
    · subst n
      have he : prefixZero N 0 = fun _ => True := by
        funext ω
        simp [prefixZero]
      rw [he]
      simp [chance, FinDist.sum_one]
      norm_num
    · exact lower_prefix hN S hθ ha (show n ≤ basicApproxCountLoopCap N by omega) h
  have ok (ω : History N) (hω : prefixZero N n ω) :
      15/16 * (8/pi^2) ≤ conditional hN S e u ω := by
    have hs := basicApproxCountStop_of_prefix hn ω hω
    have hm := hu.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs) hθ.le)
    have hf := basicApproxCount_precision_of_stop hN S ε θ e hθ hc ω hm
    have hg := basicApproxCountFinalGood_of_precision hN S ht ε e u ω (final_valid e u ω) hf
    exact le_trans (mul_le_mul (pass_lower hN S ht ω) hg (by positivity) (pass_range hN S ω).1)
      (conditional_bound hN S e u ω)
  apply lt_of_lt_of_le _ ((mul_le_mul_of_nonneg_left hz
      (show (0:ℝ) ≤ 15/16*(8/pi^2) by positivity)).trans
    (restrict_lower (doubling hN S) (prefixZero N n) (valid_probability hN S e u) ok))
  field_simp
  nlinarith only [Real.pi_pos,Real.pi_lt_d2]

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
