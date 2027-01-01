/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Distance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Length of the shortest arc in Definition 9
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {M : ℕ}


theorem turn_norm (x t u : ℝ) : ‖turn x t u‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem turn_speed (x t u : ℝ) : ‖deriv (turn x t) u‖ = |t| := by
  have h : HasDerivAt (fun v : ℝ => 2*pi*x+v*t) t u := by
    simpa using (((hasDerivAt_id' u).mul_const t).const_add (2*pi*x))
  have hh : HasDerivAt (turn x t) (turn x t u * (↑t * Complex.I)) u :=
    (h.ofReal_comp.mul_const Complex.I).cexp
  rw [hh.deriv,norm_mul,turn_norm,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

/-- Integrating the speed along a directed arc gives the absolute
value of its swept angle, including zero and full turns. -/
theorem turn_length (x t : ℝ) :
    (∫ u in (0:ℝ)..1, ‖deriv (turn x t) u‖) = |t| := by
  simp only [turn_speed,intervalIntegral.integral_const,sub_zero,one_smul]

/-- Among the arcs on the unit circle joining the two given points,
the shortest has length twice pi times the circular phase distance. -/
theorem shortest_arc (x y : ℝ) :
    IsLeast {d : ℝ | ∃ t, turn x t 0 = point x ∧ turn x t 1 = point y ∧
        (∀ u : ℝ, ‖turn x t u‖ = 1) ∧ d = ∫ u in (0:ℝ)..1, ‖deriv (turn x t) u‖}
      (2*pi*phaseDistance x y) := by
  obtain ⟨⟨t,he,ht⟩,hl⟩ := angular_distance x y
  constructor
  · exact ⟨t,by simp only [turn,point,zero_mul,add_zero],he,turn_norm x t,
      ht.trans (turn_length x t).symm⟩
  · rintro l ⟨s,_,hs,_,h⟩
    exact hl ⟨s,hs,h.trans (turn_length x s)⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
