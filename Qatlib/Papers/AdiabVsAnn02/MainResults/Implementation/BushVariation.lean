/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The four potential coefficients in the first correction to the scaled oscillator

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

/-- Quartic coefficient before taking either limit. -/
def quartField (s u : ℝ) := multiple s u*factor u rootAtSplit^4

/-- Factor of detuning times the quadratic term. -/
def pairField (s u : ℝ) := 2*multiple s u*factor u rootAtSplit^2*detuning s u

/-- Factor of the squared detuning, spatially constant only at leading order. -/
def scalarField (s u : ℝ) := multiple s u*detuning s u^2

/-- Uniform first-order expansions of the three square coefficients. -/
theorem quart_expands : Expands quartField := expands_multiple.mul (expands_factor.pow 4)

/-- Mixed spatial and time variation of the quadratic coefficient. -/
theorem pair_expands : Expands pairField :=
  (((expands_const 2).mul expands_multiple).mul (expands_factor.pow 2)).mul expands_detuning

/-- The moving scalar reference also has a first-order spatial variation. -/
theorem scalar_expands : Expands scalarField := expands_multiple.mul (expands_detuning.pow 2)

/-- Fifth-power coefficient in the signed Hamming coordinate. -/
def fifthTerm := quart_expands.first.choose

/-- Coefficient multiplying the time offset and third power of position. -/
def thirdTerm := pair_expands.first.choose

/-- Quadratic term due to the variation of the root bias. -/
def secondTerm := expands_tilt.neg.first.choose

/-- Linear term multiplying the square of the time offset. -/
def linearTerm := scalar_expands.first.choose

/-- The potential correction is used on finite low columns only. No
global lower bound for a quintic potential is presumed. -/
def adjust (α x : ℝ) :=
  fifthTerm*x^5+thirdTerm*α*x^3+secondTerm*x^2+linearTerm*α^2*x

/-- The scaled offset as a sequence for a prescribed time family. -/
def detune (S : ℕ → ℝ) (n : ℕ) := offset n (S n)

/-- Exact relation between the critical time window and bounded detuning. -/
theorem NearTime.bounded (h : NearTime S) : Rate 0 (detune S) := by
  apply rate_cancel (k := 2)
  unfold NearTime at h
  exact h.congr (Eventually.of_forall fun n => by
    rw [detune,Oscillator.offset,Oscillator.mesh,mul_div_cancel₀ _ (sq_pos_of_pos (core_pos _)).ne'])

/-- Conversely, bounded detuning is sufficient for the full family of expansions. -/
theorem near_of_bounded (h : Rate 0 (detune S)) : NearTime S := by
  refine ((power_rate 2).mul h).congr ?_
  exact Eventually.of_forall fun n => by
    rw [detune,Oscillator.offset,Oscillator.mesh,mul_div_cancel₀ _ (sq_pos_of_pos (core_pos _)).ne']

/-- Polynomial representation with the local coefficients still unexpanded. -/
theorem local_terms (s u α x : ℝ) :
    localModel s u α x =
      quartField s u*x^4+pairField s u*α*x^2+(-Oscillator.tilt s u)*x+scalarField s u*α^2 := by
  rw [localModel,quartField,pairField,scalarField]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
