/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Integral

@[expose] public section

/-!
# The measured orbit is measurable for an arbitrary random amplitude vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ensemble

open Word Modes Profile Component Pair
open Real (pi sqrt sin cos)
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials (pairSuccess product_law)
open Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost (expected)
open MeasureTheory
open Filter (Tendsto atTop)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]
variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

variable {I : Type} [Fintype I]

/-- Measurable amplitudes give a measurable component mass. -/
theorem mass_map (a : Ω → QState I) (h : ∀ j, Measurable (fun i => a i j)) :
    Measurable (fun i => mass (a i)) :=
  Finset.measurable_sum (f := fun j i => ‖a i j‖^2) _ fun j _ => (h j).norm.pow_const _

/-- A sector mean is measurable, also at a zero reference weight. -/
theorem mean_map (η : QState I) (a : Ω → QState I) (h : ∀ j, Measurable (fun i => a i j)) :
    Measurable (fun i => mean η (a i)) :=
  (Finset.measurable_sum (f := fun j i => star (η j)*a i j) _
    fun j _ => (h j).const_mul _).div_const _

omit [DecidableEq M] [DecidableEq L] in
/-- Propagation through a deterministic phase word preserves measurable amplitudes. -/
theorem orbit_map (β γ : ℝ) (η : QState (StateIndex M L)) (a : Ω → QState (StateIndex M L))
    (h : ∀ j, Measurable (fun i => a i j)) (n : ℕ) :
    ∀ j, Measurable (fun i => orbit β γ η (a i) n j) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let v (i : Ω) := phaseMarked γ (orbit β γ η (a i) n)
    have hv (j : StateIndex M L) : Measurable (fun i => v i j) := by
      cases j with
      | inl j => exact (ih (.inl j)).const_mul _
      | inr j => exact ih (.inr j)
    have hl := Finset.measurable_sum (f := fun j i => star (η j)*v i j)
      Finset.univ fun j _ => (hv j).const_mul _
    intro j
    simp only [orbit,Function.iterate_succ_apply']
    exact (hl.const_mul ((1-phase β)*η j)).sub (hv j)

/-- The actual probability at any measured integer time is a random variable. -/
theorem readout_map (β γ : ℝ) (η : QState (StateIndex M L)) (a : Ω → QState (StateIndex M L))
    (h : ∀ j, Measurable (fun i => a i j)) (n : ℕ) :
    Measurable (fun i => generalizedSuccess β γ η (a i) n) := by
  simp only [readout,success,Component.marked]
  exact mass_map _ (fun j => orbit_map β γ η a h n (.inl j))

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
