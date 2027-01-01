/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ensemble.Observable

@[expose] public section

/-!
# Measurability of the actual continuous envelope, without requiring an argument selection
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

omit [DecidableEq M] [DecidableEq L] in
/-- The magnitude of the real envelope uses only finite arithmetic on
the initial amplitudes. No measurable choice of an unknown phase is needed. -/
theorem envelope_map (β γ : ℝ) (η : QState (StateIndex M L)) (a : Ω → QState (StateIndex M L))
    (h : ∀ j, Measurable (fun i => a i j)) :
    Measurable (fun i => envelope β γ η (a i)) := by
  let w := mass (good η)
  have hk : Measurable (fun i => k η (a i)) :=
    mean_map (good η) (fun i => good (a i)) (fun j => h (.inl j))
  have hl : Measurable (fun i => l η (a i)) :=
    mean_map (bad η) (fun i => bad (a i)) (fun j => h (.inr j))
  have hr : Measurable (fun i => mass (Component.residual (good η) (good (a i)))) :=
    mass_map _ (fun j => (h (.inl j)).sub (hk.const_mul _))
  have hc (r : ℂ) : Measurable (fun i => coefficient (aa β γ w) (bb β w)
      (phase (plus β γ w)) (phase (minus β γ w)) (k η (a i)) (l η (a i)) r) :=
    ((hk.const_mul _).sub (hl.const_mul _)).div_const _
  by_cases he : 0 < w ∧ w < 1 ∧ phase β ≠ 1
  · have h' : 0 < mass (good η) ∧ mass (good η) < 1 ∧ phase β ≠ 1 := he
    simp only [envelope,ite_eq_left h']
    exact hr.add ((((hc (phase (minus β γ w))).norm.add
      (hc (phase (plus β γ w))).norm).pow_const (2:ℕ)).const_mul _)
  · have h' : ¬(0 < mass (good η) ∧ mass (good η) < 1 ∧ phase β ≠ 1) := he
    simp only [envelope,ite_eq_right h']
    exact mass_map _ (fun j => h (.inl j))

end Qatlib.Papers.RecurGrover00.MainResults.Ensemble
