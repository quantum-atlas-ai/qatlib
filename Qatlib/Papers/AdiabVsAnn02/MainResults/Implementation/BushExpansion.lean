/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring the exact physical diagonal and kinetic coefficients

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

/-- The scaled quadratic coefficient of the physical Hamiltonian. -/
def parameter (S : ℕ → ℝ) (n : ℕ) := secondPower*detune S n

/-- Common origin removed from both ordered levels in oscillator units. -/
def referenceLevel (S : ℕ → ℝ) (β : ℝ) (n : ℕ) := constantTerm (detune S n)+β

/-- The quadratic coefficient remains bounded in the critical region. -/
theorem NearTime.parameter (hs : NearTime S) : Rate 0 (Correction.parameter S) :=
  hs.bounded.left _

/-- The additive reference remains bounded as well. -/
theorem NearTime.reference (hs : NearTime S) (β : ℝ) : Rate 0 (referenceLevel S β) := by
  have hh := ((hs.bounded.left (detuning critical Oscillator.center)).pow 2).left
    (multiple critical Oscillator.center)
  exact hh.add (constant_rate β)

/-- Pointwise control of the exact discrepancy of the diagonal, retaining
the full root correction and both edge deficits. -/
theorem NearTime.diagonal_error (hs : NearTime S) (β : ℝ) :
    Spread 2 (fun n i => Oscillator.weight n (S n) β i-
      (localModel (S n) (pos n i) (detune S n) (point n i)+β)) := by
  have hh := (power_rate 2).div (hs.limit.const_sub 1) (sub_pos.mpr split_in.2).ne'
  have ht := (power_rate 2).spread.mul (inverse_span.pow 3)
  apply (hh.spread.add ht).le
  filter_upwards [hs.inside,eventually_ge_atTop 1] with n hn hm i hi
  obtain ⟨hl,hu⟩ := Oscillator.diagonal_error hm hn hi β
  unfold detune
  have he : 0 ≤ core n^2/(1-S n) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hn.2.le)
  have hv : 0 ≤ core n^2/Critical.span (pos n i)^3 :=
    div_nonneg (sq_nonneg _) (pow_pos (span_pos (pos_range hi)) 3).le
  rw [inv_pow,← div_eq_mul_inv,abs_of_nonneg (add_nonneg he hv)]
  unfold Oscillator.mesh at hl hu
  exact abs_le.mpr ⟨by linarith only [hl,hv],by linarith only [hu,he]⟩

/-- The limiting potential contains exactly the indicated scalar origin. -/
theorem potential_eq (S : ℕ → ℝ) (β x : ℝ) (n : ℕ) :
    Oscillator.potential (detune S n) x+β =
      quartic (parameter S n) x+referenceLevel S β n := by
  rw [polynomial,parameter,referenceLevel,quartic,Hermite.bias]
  ring

/-- Expansion of the original finite diagonal at every site, including
the first and the last. Both the fifth and second powers contribute. -/
theorem NearTime.diagonal (hs : NearTime S) (β : ℝ) :
    Spread 2 (fun n i => Oscillator.weight n (S n) β i-
      (quartic (Correction.parameter S n) (point n i)+referenceLevel S β n)-
        core n*adjust (detune S n) (point n i)) := by
  refine ((hs.diagonal_error β).add (expand_model hs)).congr ?_
  filter_upwards with n i _
  rw [← potential_eq]
  ring

/-- The kinetic coefficient has the same weighted order of accuracy. -/
theorem NearTime.kinetic (hs : NearTime S) :
    Spread 2 (fun n i => Oscillator.tension n (S n) i-kineticRate-core n*kineticTerm*point n i) := by
  have ht := hs.tension
  unfold Jet at ht
  exact ht.congr (Eventually.of_forall fun _ _ _ => by rw [distance];ring)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
