/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Heavy
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Iterated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full logarithmic order of the harmonic boundary case

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior.Zipf
open Strategy.Unknown
variable {n : ℕ}

/-- Logarithmic factors suppressed in Figure 1 at k = −1. -/
def rate (n : ℕ) := Real.sqrt n / Real.log n * Real.log (Real.log n)

theorem cost_window (hn : 1 ≤ n) (he : 2 ≤ Real.log (Real.log n)) :
    rate n ≤ 4 * comparison (powerLawProb (-1) n) ∧
    comparison (powerLawProb (-1) n) ≤ 4 * rate n := by
  obtain ⟨hp,hl,hq,hz,hb⟩ := logarithms hn he
  obtain ⟨ha,hc⟩ := log_tail hn
  let u := Real.sqrt n / Real.log n
  let v := Real.sqrt n / harmSum n
  let z := Real.log (Real.log n)
  have hv : 0 ≤ v := div_nonneg (Real.sqrt_nonneg _) (harmSum_nonneg _)
  have hz' : 0 ≤ z := by dsimp [z];linarith only [he]
  have hu : v ≤ u := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp hl
  have hd : u ≤ 2*v := by
    have hh := hp.trans_le hl
    unfold u v
    rw [← mul_div_assoc,div_le_div_iff₀ hp hh]
    linarith only [mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg (n:ℝ))]
  have ht : z/2 ≤ harmSum n - harmSum (threshold n) := by
    unfold z
    linarith only [he,hz,ha]
  have hw : 4 + (harmSum n - harmSum (threshold n)) ≤ 4*z := by
    unfold z
    linarith only [he,hb,hc]
  rw [decomposition hn]
  change u*z ≤ 4*(head n + v*(harmSum n-harmSum (threshold n))) ∧
    head n + v*(harmSum n-harmSum (threshold n)) ≤ 4*(u*z)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hd hz',mul_le_mul_of_nonneg_left ht hv,
      head_nonneg n]
  · have hh : head n ≤ 4*v := head_upper hn
    linarith only [mul_le_mul_of_nonneg_right hu hz',mul_le_mul_of_nonneg_left hw hv,hh]

/-- Supplement to Proposition 3.4. At the harmonic boundary the specific
stopping rule saves a log n / log log n factor relative to the generic bound. -/
theorem critical : IsTheta atTop (T (-1)) rate := by
  have he : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop 2)
  have hb : ∀ᶠ n : ℕ in atTop,
      ‖T (-1) n‖ ≤ 1012 * ‖rate n‖ ∧ ‖rate n‖ ≤ 512 * ‖T (-1) n‖ := by
    filter_upwards [he,eventually_ge_atTop 1] with n hn h
    have h0 : 0 ≤ rate n := mul_nonneg
      (div_nonneg (Real.sqrt_nonneg _) (logarithms h hn).1.le) (by linarith only [hn])
    obtain ⟨ha,hc⟩ := cost_window h hn
    obtain ⟨_,hd,hf⟩ := two_sided h (law h (-1))
    rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (nonnegative _ h)]
    unfold T
    constructor <;> linarith only [ha,hc,hd,hf]
  exact ⟨IsBigO.of_bound 1012 (hb.mono fun _ h => h.1),
    IsBigO.of_bound 512 (hb.mono fun _ h => h.2)⟩

end Prior.Zipf

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
