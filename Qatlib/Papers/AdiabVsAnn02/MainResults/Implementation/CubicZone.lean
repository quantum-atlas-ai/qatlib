/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform phase and amplitude remainders on closed subintervals

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {J : Set ℝ} {L M R ζ : ℝ}

/-- An arbitrary compact interval on one side of the excluded well. -/
structure Zone (a b : ℝ) (J : Set ℝ) : Prop where
  compact : IsCompact J
  segment : Set.OrdConnected J
  inside : J ⊆ lane a b

/-- Third-order control of the change in action with either sign of the step. -/
theorem Wing.action_error (hw : Wing q t a b) (hJ : Zone a b J) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ J, ∀ y ∈ J,
      |path q t a b y-path q t a b x-(y-x)*pitch q t a b x-
        (y-x)^2*deriv (pitch q t a b) x/2| ≤ C*|y-x|^3 := by
  have ha := fun x hx => hw.pitch_analytic (x := x) (hJ.inside hx)
  obtain ⟨C,hc,h⟩ := bound_compact hJ.compact
    (F := deriv (deriv (pitch q t a b))) (fun x hx => (ha x hx).deriv.deriv.continuousAt)
  exact ⟨C,hc,fun _ hx _ hy => second_bound hJ.segment hx hy
    (fun _ hz => hw.path_derivative (hJ.inside hz))
    (fun z hz => (ha z hz).differentiableAt.hasDerivAt)
    (fun z hz => (ha z hz).deriv.differentiableAt.hasDerivAt) hc.le h⟩

/-- The logarithmic correction is twice differentiable uniformly over a
compact set of detunings. -/
def gainCurvature (q : ℕ) (t a b κ x : ℝ) :=
  mix κ (deriv (transport q t a b 0) x) (deriv (transport q t a b 1) x)

/-- Second-order control of log-amplitudes for a moving detuning. -/
theorem Wing.gain_error (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ M → ∀ x ∈ J, ∀ y ∈ J,
      |gain q t a b κ y-gain q t a b κ x-(y-x)*slopeAt q t a b κ x| ≤
        C*|y-x|^2 := by
  have ha := fun x hx κ => hw.transport_analytic (x := x) (hJ.inside hx) κ
  obtain ⟨C,hc,h⟩ := bound_compact (hJ.compact.prod (isCompact_Icc (a := -M) (b := M)))
    (F := fun p => gainCurvature q t a b p.2 p.1) (by
      intro p hp
      have h₁ := (ha _ hp.1 0).deriv.continuousAt
      have h₂ := (ha _ hp.1 1).deriv.continuousAt
      unfold gainCurvature mix
      exact ((continuousAt_const.sub continuousAt_snd).mul (h₁.comp continuousAt_fst)).add
        (continuousAt_snd.mul (h₂.comp continuousAt_fst)))
  refine ⟨C,hc,?_⟩
  intro κ hk x hx y hy
  refine first_bound (Q := gainCurvature q t a b κ) hJ.segment hx hy
    (fun _ hz => hw.gain_derivative (hJ.inside hz) κ) ?_ (fun z hz => h (z,κ) ⟨hz,abs_le.mp hk⟩)
  intro z hz
  exact (((ha z hz 0).differentiableAt.hasDerivAt).const_mul (1-κ)).add
    (((ha z hz 1).differentiableAt.hasDerivAt).const_mul κ)

/-- Strict lower bound for the divided transport speed on a fixed zone. -/
theorem Wing.speed_floor (hw : Wing q t a b) (hJ : Zone a b J) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ J, c ≤ speed q t a b x := by
  rcases J.eq_empty_or_nonempty with h|h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  obtain ⟨x,hx,he⟩ := hJ.compact.exists_isMinOn h (f := speed q t a b) (by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    unfold speed bond
    exact ContinuousAt.mul (by fun_prop) (hw.incline_analytic (hJ.inside hy)).continuousAt)
  exact ⟨_,hw.speed_pos (hJ.inside hx),fun _ hy => he hy⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
