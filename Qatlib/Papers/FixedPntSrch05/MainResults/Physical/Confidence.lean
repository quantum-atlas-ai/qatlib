/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed confidence and the two-sided maximum-query scale

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open ErrorScaling Real

/-- An explicit upper budget for a fixed allowed error d. -/
def budget (f d : ℝ) := ⌈log (1/d) / (2*f)⌉₊

/-- Rounding upward costs less than one additional probe. -/
theorem price (hf : 0 < f) (hd : 0 < d) (hd' : d < 1) :
    log (1/d)/2 ≤ (budget f d : ℝ) * f ∧
      (budget f d : ℝ) * f < log (1/d)/2 + f := by
  have hp := log_pos (one_lt_one_div hd hd')
  have h₁ : log (1/d) / (2*f) ≤ (budget f d : ℝ) := Nat.le_ceil _
  have h₂ : (budget f d : ℝ) < log (1/d) / (2*f) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ha := (div_le_iff₀ (by positivity : 0 < 2*f)).mp h₁
  have hb := (lt_div_iff₀ (by positivity : 0 < 2*f)).mp (sub_lt_iff_lt_add.mpr h₂)
  constructor <;> linarith only [ha,hb]

/-- Strict success at this upper budget, including when initial success is one. -/
theorem confident (hf : 0 < f) (hu : f ≤ 1) (hd : 0 < d) (hd' : d < 1) :
    miss f (budget f d) < d := by
  refine (error_le_exp_neg f hf.le hu _).trans_lt ?_
  conv_rhs => rw [← exp_log hd]
  have hl := (price hf hd hd').1
  rw [one_div,log_inv] at hl
  apply exp_lt_exp.mpr
  linarith only [hl,hf]

/-- Even a non-strict threshold cannot be met with a substantially
smaller maximum budget in a rare-target sequence. -/
theorem price_lower (hf : 0 ≤ f) (hu : f ≤ 1/2) (hd : 0 < d)
    (hsmall : f ≤ log (1/d)/4) (hs : miss f q ≤ d) :
    log (1/d)/8 ≤ (q:ℝ) * f := by
  have hl := (necessary hf hu q).trans hs
  conv_rhs at hl => rw [← exp_log hd]
  rw [exp_le_exp] at hl
  rw [one_div,log_inv] at hsmall ⊢
  linarith only [hsmall,hl]

/-- Uniform two-sided constants for fixed d as f decreases to zero. -/
theorem fixed_confidence (hd : 0 < d) (hd' : d < 1) :
    ∃ a b t : ℝ, 0 < a ∧ 0 < b ∧ 0 < t ∧ ∀ f, 0 < f → f ≤ t →
      (miss f (budget f d) < d ∧ (budget f d:ℝ) ≤ b/f) ∧
      (∀ q, miss f q ≤ d → a/f ≤ (q:ℝ)) := by
  have hp := log_pos (one_lt_one_div hd hd')
  refine ⟨log (1/d)/8,log (1/d)/2+1,min (1/2) (log (1/d)/4),
    by positivity,by positivity,by positivity,?_⟩
  intro f hf hu
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hu
  refine ⟨⟨confident hf (by linarith) hd hd', (le_div_iff₀ hf).mpr ?_⟩,?_⟩
  · linarith [(price hf hd hd').2]
  · exact fun q h => (div_le_iff₀ hf).mpr (price_lower hf.le h₀ hd h₁ h)

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
