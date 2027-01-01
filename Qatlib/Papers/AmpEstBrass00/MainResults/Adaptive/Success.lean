/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Relative
public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success of both implementations of Basic Approx_Count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

def conditionalRate (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (test : Bool) (ω : History N) :=
  let r := continueRate hN S test ω
  (1-r) * (if relative ε S.card 0 then 1 else 0) + r * finalChance hN S e u d ω

theorem basic_rate (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (test : Bool) :
    probability hN S (relative ε S.card) (basic N e u d test) =
      (doubling hN S).expect (conditionalRate hN S e u d test) := by
  rw [probability,basic,loop_average]
  congr 1
  funext ω
  rw [basic_end_eval,zero_mul,zero_add,zero_mul,zero_add]
  rfl

theorem basic_empty (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1)
    (hd : permissible N d) (test : Bool) :
    probability hN ∅ (fun x => x = 0) (basic N e u d test) = 1 := by
  have hh : (relative ε (∅ : Finset (Fin N)).card) = fun x => x = 0 := by
    funext x
    simp [relative]
  rw [← hh,basic_rate]
  apply fixed_on_support
  intro ω _
  have he : relative ε (∅ : Finset (Fin N)).card 0 := by simp [relative]
  simp only [conditionalRate,ite_eq_left he,final_empty hN e u hd]
  ring

theorem success_lower (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) (d : (m : ℕ) → Fin m → ℤ) (test : Bool) (ω : History N) :
    15/16 * finalChance hN S e u d ω ≤ conditionalRate hN S e u d test ω := by
  have hl : 15/16 ≤ continueRate hN S test ω := by
    cases test
    · norm_num [continueRate]
    · exact Basic.pass_lower hN S ht ω
  have hu : continueRate hN S test ω ≤ 1 := by
    cases test
    · exact le_rfl
    · exact (Basic.pass_range hN S ω).2
  have hf : 0 ≤ finalChance hN S e u d ω := by
    rw [finalChance,terminal]
    exact positive_chance _ _
  apply le_add_of_nonneg_of_le _ (mul_le_mul_of_nonneg_right hl hf)
  exact mul_nonneg (sub_nonneg.mpr hu) (by split <;> norm_num)

theorem basic_positive (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) (hd : permissible N d) (test : Bool) :
    2/3 < probability hN S (relative ε S.card) (basic N e u d test) := by
  rw [basic_rate]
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
      15/16 * (8/pi^2) ≤ conditionalRate hN S e u d test ω := by
    have hs := basicApproxCountStop_of_prefix hn ω hω
    have hm := hu.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs) hθ.le)
    have hf := basicApproxCount_precision_of_stop hN S ε θ e hθ hc ω hm
    have hg := final_chance_bound hN S ht e u hd ω hf
    exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 15/16)).trans
      (success_lower hN S ht e u d test ω)
  have valid (ω : History N) : 0 ≤ conditionalRate hN S e u d test ω := by
    apply le_trans _ (success_lower hN S ht e u d test ω)
    rw [finalChance,terminal]
    exact mul_nonneg (by norm_num) (positive_chance _ _)
  apply lt_of_lt_of_le _ ((mul_le_mul_of_nonneg_left hz
      (show (0:ℝ) ≤ 15/16*(8/pi^2) by positivity)).trans
    (restrict_lower (doubling hN S) (prefixZero N n) valid ok))
  field_simp
  nlinarith only [Real.pi_pos,Real.pi_lt_d2]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
