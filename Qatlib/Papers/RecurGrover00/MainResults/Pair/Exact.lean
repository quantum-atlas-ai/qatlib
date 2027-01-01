/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Protocol

@[expose] public section

/-!
# The literal pair of integer times when half a period is integral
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

/-- Under the integer spacing condition, the two probabilities average
to the baseline exactly. One is at least half the real maximum. -/
theorem separated {d A D φ : ℝ} {p : ℕ → ℝ} (h : signal d A D φ p)
    (t n : ℕ) (hn : d*n = pi/2) :
    p t + p (t+n) = 2*A ∧ (A+D)/2 ≤ max (p t) (p (t+n)) := by
  have he : p t + p (t+n) = 2*A := by
    rw [h.2.2.2,h.2.2.2,Nat.cast_add,
      show 2*(d*(t+n:ℝ)+φ) = 2*(d*t+φ)+pi by linarith,Real.cos_add_pi]
    ring
  exact ⟨he,by linarith only [he,h.2.1,le_max_left (p t) (p (t+n)),
    le_max_right (p t) (p (t+n))]⟩

/-- The exact source rule on its domain, with both readouts at actual
iteration counts. Independent restarts cost at most four divided by the peak. -/
theorem original (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1)
    (t n : ℕ) (hn : ω β γ (mass (good η))*n = pi/2) :
    let p := generalizedSuccess β γ η a
    let P := envelope β γ η a
    P/2 ≤ max (p t) (p (t+n)) ∧
      (0 < P → expected (pairSuccess (p t) (p (t+n))) 2 ≤ 4/P) := by
  intro p P
  have he : clock β γ (mass (good η)) = ω β γ (mass (good η)) :=
    ite_eq_left ⟨hw,hu,hβ⟩
  obtain ⟨A,D,φ,h,hp⟩ := canonical β γ η a hη ha
  have hh := fixed β γ η a hη ha t
  dsimp only at hh
  have hr := range β γ (mass (good η))
  rw [chance,exact_spacing hr.1 hr.2 _ t n (by rw [he,hn])] at hh
  refine ⟨?_,hh.2.2⟩
  unfold P
  rw [hp]
  exact (separated h t n (by rw [he,hn])).2

/-- A fixed time with positive measured probability is a geometric trial.
The reciprocal is conditional on the selected time. -/
theorem same_time (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a) (t : ℕ)
    (hp : 0 < generalizedSuccess β γ η a t) :
    let p := generalizedSuccess β γ η a t
    expected p 1 = 1/p ∧ HasSum (fun n : ℕ => (1-p)^n*p) 1 := by
  obtain ⟨_,_,_,h,_⟩ := canonical β γ η a hη ha
  have hh := geometric hp (interval h t).1.2 1
  exact ⟨hh.2.1,hh.1⟩

end Qatlib.Papers.RecurGrover00.MainResults.Pair
