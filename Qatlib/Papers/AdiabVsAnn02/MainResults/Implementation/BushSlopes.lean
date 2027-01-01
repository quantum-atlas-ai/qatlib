/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushElementary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expansion of the tilted quartic coefficients at the critical point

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

/-- A change of sign leaves the expansion property unchanged. -/
theorem Expands.neg (h : Expands W) : Expands (fun s u => -W s u) := by
  simpa only [zero_sub] using (expands_const 0).sub h

/-- Divided differences with a positive pair of denominators. -/
theorem expands_slope {F₁ F₂ F₃ F₄ F₅ : ℝ → ℝ → ℝ}
    (ha : Expands F₁) (hb : Expands F₂) (hc : Expands F₃) (hd : Expands F₄)
    (he : Expands F₅) (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < F₃ critical u)
    (hq : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < F₄ critical u) :
    Expands (fun s u => Oscillator.slope (F₁ s u) (F₂ s u) (F₃ s u) (F₄ s u) (F₅ s u)) :=
  (hb.sub ((ha.div hd hq).mul he)).div hc hp

/-- No singularity arises from evaluating the time divided difference
at exactly the critical point. -/
theorem expands_fieldSlope : Expands (fun s _ => fieldSlope s) :=
  ((expands_const 2).mul ((expands_time.add (expands_const critical)).sub
    (expands_const 1))).div (expands_length.add (expands_const (Oscillator.length critical)))
    fun _ _ => add_pos (length_pos _) (length_pos _)

/-- The field detuning coefficient inside the reduced square. -/
theorem expands_detuning : Expands detuning := by
  have ht (a b : ℝ) := expands_slope (expands_const a) (expands_const b) expands_length
    (expands_const (Oscillator.length critical)) expands_fieldSlope
    (fun _ _ => length_pos _) (fun _ _ => length_pos _)
  exact ((ht critical 1).neg.mul expands_span).add
    ((ht (1-critical) (-1)).mul ((expands_const 1).sub expands_layer))

/-- The bias from the exact root energy retains its own first correction. -/
theorem expands_tilt : Expands Oscillator.tilt := by
  have ht := expands_const Oscillator.center
  have hf := expands_radial expands_layer
  have hg := expands_radial ht
  have hp (u : ℝ) := radial_pos split_in.2 u
  have hv := ((expands_time.pow 2).mul (expands_layer.add ht)).div
    (hf.add hg) fun _ _ => add_pos (hp _) (hp _)
  have hs := expands_slope (expands_time.mul ht) expands_time hf hg hv
    (fun _ _ => hp _) (fun _ _ => hp _)
  exact (((expands_const 3).mul expands_time).div (expands_const 4)
    (fun _ _ => by norm_num)).mul hs

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
