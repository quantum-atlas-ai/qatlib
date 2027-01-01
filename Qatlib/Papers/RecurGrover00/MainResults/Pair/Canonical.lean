/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Restart
public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Cost

@[expose] public section

/-!
# The explicit source envelope as the benchmark for repetition
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile Component
open Real (pi sqrt sin cos)
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials (pairSuccess product_law)
open Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost (expected)
open Filter (Tendsto atTop)
open scoped Topology

variable {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]

/-- Continuous envelope (4.1) evaluated at the initial state. The
nonconstant branch is used only under the mixing hypotheses below. -/
def envelope (β γ : ℝ) (η a : QState (StateIndex M L)) : ℝ :=
  let w := mass (good η)
  if 0 < w ∧ w < 1 ∧ phase β ≠ 1 then
    peak (mass (residual (good η) (good a))) w
      (z₁ β γ w (k η a) (l η a)) (z₂ β γ w (k η a) (l η a))
  else mass (good a)

/-- In the constant branches no phase separation is needed. Use a
dummy quarter-frequency clock to select legal experiments uniformly. -/
def clock (β γ w : ℝ) : ℝ :=
  if 0 < w ∧ w < 1 ∧ phase β ≠ 1 then ω β γ w else pi/2

/-- The scheduling frequency is always strictly within its domain. -/
theorem range (β γ w : ℝ) : 0 < clock β γ w ∧ clock β γ w < pi := by
  unfold clock
  split
  next h => exact interior γ h.1 h.2.1 h.2.2
  next => constructor <;> linarith [Real.pi_pos]

/-- The actual orbital coefficients determine a bounded profile with
the explicit envelope, even when the integer samples alone would not
uniquely determine an interpolation. -/
theorem canonical (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a) :
    ∃ A D φ, signal (clock β γ (mass (good η))) A D φ (generalizedSuccess β γ η a) ∧
      envelope β γ η a = A+D := by
  let w := mass (good η)
  by_cases h : 0 < w ∧ w < 1 ∧ phase β ≠ 1
  · let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    let R := mass (residual (good η) (good a))
    obtain ⟨hl,hr,he⟩ := bounds (show 0 ≤ R from Component.nonneg _) h.1.le u v
    refine ⟨average R w u v,swing w u v,shift u v,⟨hl,hr,?_,?_⟩,?_⟩
    · rw [← he]
      exact (ceiling β γ η a hη ha h.1 h.2.1 h.2.2).trans
        (sub_le_self _ (Component.nonneg _))
    · intro t
      rw [readout,clock,ite_eq_left h]
      exact Profile.signal β γ η a hη h.1 h.2.1 h.2.2 t
    · unfold envelope
      dsimp only
      rw [ite_eq_left h]
      exact he
  refine ⟨mass (good a),0,0,⟨le_refl _,Component.nonneg _,?_,?_⟩,?_⟩
  · linarith [total a ha,Component.nonneg (bad a)]
  · intro t
    rw [readout,zero_mul,sub_zero]
    by_cases hβ : phase β = 1
    · exact no_mixing hβ γ η a t
    rcases (Component.nonneg (good η)).eq_or_lt with h₀|hw
    · exact zero_marked β γ η a h₀.symm t
    have hb : mass (bad η) = 0 := by
      by_contra he
      have hh := lt_of_le_of_ne (Component.nonneg (bad η)) (Ne.symm he)
      exact h ⟨hw, by unfold w;linarith [total η hη], hβ⟩
    exact zero_unmarked β γ η a hη ha hb t
  · unfold envelope
    dsimp only
    rw [ite_eq_right h,add_zero]

end Qatlib.Papers.RecurGrover00.MainResults.Pair
