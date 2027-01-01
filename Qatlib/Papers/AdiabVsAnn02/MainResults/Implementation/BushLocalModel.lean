/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expansion of the local model at bounded but varying detuning

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- The polynomial correction is at most order zero on moment-controlled arrays. -/
theorem adjust_bound (hs : NearTime S) :
    Spread 0 (fun n i => adjust (detune S n) (point n i)) := by
  have hh := hs.bounded.spread
  have ht := point_spread
  exact ((((ht.pow 5).left fifthTerm).add ((hh.left thirdTerm).mul (ht.pow 3))).add
    ((ht.pow 2).left secondTerm)).add (((hh.pow 2).left linearTerm).mul ht)

/-- A single polynomial, independent of the schedule, gives the complete
first potential correction before the diagonal error is restored. -/
theorem expand_model (hs : NearTime S) :
    Spread 2 (fun n i => localModel (S n) (pos n i) (detune S n) (point n i)-
      Oscillator.potential (detune S n) (point n i)-core n*adjust (detune S n) (point n i)) := by
  have h₄ := quart_expands.first.choose_spec S hs
  have h₂ := pair_expands.first.choose_spec S hs
  have h₀ := scalar_expands.first.choose_spec S hs
  have h₁ := expands_tilt.neg.first.choose_spec S hs
  have ht := hs.bounded.spread
  have hx := point_spread
  unfold Jet at h₄ h₂ h₀ h₁
  have hh := (((h₄.mul (hx.pow 4)).add ((h₂.mul ht).mul (hx.pow 2))).add
    (h₁.mul hx)).add (h₀.mul (ht.pow 2))
  refine hh.congr ?_
  filter_upwards with n i _
  rw [local_terms,Oscillator.potential,local_terms,adjust,distance]
  ring!

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
