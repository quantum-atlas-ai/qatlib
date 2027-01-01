/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Canonical

@[expose] public section

/-!
# Two true measured experiments and their repeated cost on an arbitrary ensemble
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

variable {I : Type} [Fintype I]

/-- A single nominal round uses the original iteration word, with the
second clock randomized independently between neighboring integers. -/
def chance (d : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  pairSuccess (p t) (second d p t)

/-- The fourfold repetition comparison on measured orbit laws for any
finite ensemble. The envelope is computed separately for each prepared
state. It is never used to select the two times. -/
theorem protocol (β γ : ℝ) (η : QState (StateIndex M L)) (hη : Normalized η)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1)
    (a : I → QState (StateIndex M L)) (ha : ∀ i, Normalized (a i)) (t check : ℕ) :
    let d := clock β γ (mass (good η))
    let P := ∑ i, μ i * envelope β γ η (a i)
    let p := marginal μ (fun i => generalizedSuccess β γ η (a i))
    let q := chance d p t
    P/2 ≤ q ∧ q ≤ 1 ∧ 1-q = (1-p t)*(1-second d p t) ∧
    (0 < P → HasSum (fun n : ℕ => (1-q)^n*q) 1 ∧
      expected q 2 ≤ 4/P ∧ expected q (allowance d t check) ≤ 2*allowance d t check/P ∧
      Tendsto (fun n : ℕ => (1-q)^n) atTop (𝓝 0)) := by
  intro d P p q
  choose A D φ h using fun i => canonical β γ η (a i) hη (ha i)
  have hh := range β γ (mass (good η))
  obtain ⟨hl,hr,hq,he⟩ := ensemble hh.1 hh.2 μ hμ hm
    (fun i => generalizedSuccess β γ η (a i)) A D φ (fun i => (h i).1) t
  have hp : P/2 ≤ q := by
    have hs : P = ∑ i, μ i * (A i + D i) :=
      Finset.sum_congr rfl fun i _ => congrArg (μ i * ·) (h i).2
    rw [hs]
    exact hl.trans hr
  refine ⟨hp,hq,he,fun hP => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,_,h₄⟩ := four hP hp hq (Nat.cast_nonneg (α := ℝ) (allowance d t check))
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- A fixed unknown initial state is the one-point special case. -/
theorem fixed (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a) (t : ℕ) :
    let d := clock β γ (mass (good η))
    let P := envelope β γ η a
    let q := chance d (generalizedSuccess β γ η a) t
    P/2 ≤ q ∧ q ≤ 1 ∧ (0 < P → expected q 2 ≤ 4/P) := by
  intro d P q
  obtain ⟨A,D,φ,h,he⟩ := canonical β γ η a hη ha
  obtain ⟨ha',hb⟩ := range β γ (mass (good η))
  have hp := hit ha' hb h t
  have hl : P/2 ≤ q := by unfold P;rw [he];exact hp.1
  exact ⟨hl,hp.2.1,fun hP => (four hP hl hp.2.1 zero_le_one).2.2.1⟩

end Qatlib.Papers.RecurGrover00.MainResults.Pair
