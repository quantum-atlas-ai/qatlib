/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Program
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Realization of every initial and reference pair, including sparse supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Word

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary

variable {I M L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]

omit [DecidableEq I] in
/-- A normalized state has an available initialization label. -/
theorem inhabited (a : QState I) (ha : Normalized a) : Nonempty I := by
  by_contra h
  have : IsEmpty I := not_nonempty_iff.mp h
  simp [Normalized] at ha

/-- The exact output probabilities of the iterated map on the marked set. -/
def success (β γ : ℝ) (η a : QState (StateIndex M L)) (t : ℕ) : ℝ :=
  MeasureProb (orbit β γ η a t) (generalizedMarkedEvent M L)

/-- Supply a preparation from any input label and a unitary with any desired
reference column. The resulting charged circuit works at every integer time. -/
theorem realize (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (s j : StateIndex M L) :
    ∃ A B : Matrix (StateIndex M L) (StateIndex M L) ℂ,
      A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧
      ApplyGate A (Ket s) = η ∧ ApplyGate B (Ket j) = a ∧
      ∀ β γ t,
        let w := program B A s β t
        let out := Run (generalizedPhaseQuery γ) w (Ket j)
        IsUnitaryCircuit w ∧ QueryCount w = t ∧ GateCount w = 3*t+1 ∧
        Normalized out ∧ out = orbit β γ η a t ∧
        MeasureProb out (generalizedMarkedEvent M L) = success β γ η a t := by
  obtain ⟨A,hA,h₁⟩ := prepare s η hη
  obtain ⟨B,hB,h₂⟩ := prepare j a ha
  refine ⟨A,B,hA,hB,h₁,h₂,?_⟩
  intro β γ t w out
  obtain ⟨hl,hq,hg⟩ := resources B A s β t hB hA
  have he : out = orbit β γ η a t := by
    simpa only [h₁,h₂] using (measured A hA s β γ B j t).1
  exact ⟨hl,hq,hg,hl.normalized_run (phase_query γ) (normalized_ket j),he,by rw [he]; rfl⟩

/-- Normalization is preserved for all iteration counts. -/
theorem normalized (β γ : ℝ) (η a : QState (StateIndex M L))
    (hη : Normalized η) (ha : Normalized a) (t : ℕ) :
    Normalized (orbit β γ η a t) := by
  classical
  obtain ⟨s⟩ := inhabited a ha
  obtain ⟨_,_,_,_,_,_,h⟩ := realize η a hη ha s s
  obtain ⟨_,_,_,hv,he,_⟩ := h β γ t
  exact he ▸ hv

/-- The concrete readout is the same as the legacy signed-diffusion macro. -/
theorem readout (β γ : ℝ) (η a : QState (StateIndex M L)) (t : ℕ) :
    generalizedSuccess β γ η a t = success β γ η a t := by
  rw [generalizedSuccess, run_generalized_iterations]
  rfl

end Qatlib.Papers.RecurGrover00.MainResults.Word
