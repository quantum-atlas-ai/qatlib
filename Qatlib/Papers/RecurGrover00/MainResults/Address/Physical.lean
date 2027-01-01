/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Address.Program
public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Physical

@[expose] public section

/-!
# One fixed search circuit and its law for every marked set
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Address

open Word
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Matrix
open Component Modes

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The frequency uses the marked weight in the original register. -/
theorem weight (S : Finset X) (η : QState X) :
    mass (good (relabelState (layout S) η)) = MeasureProb η S := by
  rw [← marked,← event,measureProb_relabelState]

/-- Choose both gates before the oracle is specified. Their columns, all
operation counts, and the bounded cosine law hold for every marked set
and every pair of phases, even when the reference vanishes on one side. -/
theorem uniform (η a : QState X) (hη : Normalized η) (ha : Normalized a) (s j : X) :
    ∃ A B : Matrix X X ℂ,
      A ∈ unitaryGroup X ℂ ∧ B ∈ unitaryGroup X ℂ ∧
      ApplyGate A (Ket s) = η ∧ ApplyGate B (Ket j) = a ∧
      ∀ (S : Finset X) (β γ : ℝ), oracle S γ ∈ unitaryGroup X ℂ ∧
        ∃ C D φ : ℝ, 0 ≤ D ∧ D ≤ C ∧ C+D ≤ 1 ∧
          ∀ t : ℕ,
            let w := program B A s β t
            let out := Run (oracle S γ) w (Ket j)
            IsUnitaryCircuit w ∧ QueryCount w = t ∧ GateCount w = 3*t+1 ∧
            Normalized out ∧ MeasureProb out S =
              C - D * Real.cos (2 * (ω β γ (MeasureProb η S) * t + φ)) := by
  obtain ⟨A,hA,h₁⟩ := prepare s η hη
  obtain ⟨B,hB,h₂⟩ := prepare j a ha
  refine ⟨A,B,hA,hB,h₁,h₂,?_⟩
  intro S β γ
  obtain ⟨C,D,φ,h₃,h₄,h₅,h⟩ := Profile.physical β γ _ _
    (normalized_relabelState (layout S) hη) (normalized_relabelState (layout S) ha)
  refine ⟨legal _ _, C,D,φ,h₃,h₄,h₅,?_⟩
  intro t w out
  obtain ⟨hl,hq,hg⟩ := resources B A s β t hB hA
  refine ⟨hl,hq,hg,hl.normalized_run (legal _ _) (normalized_ket j),?_⟩
  dsimp [out,w]
  rw [measurement A B hA,h₁,h₂,h t,weight]

end Qatlib.Papers.RecurGrover00.MainResults.Address
