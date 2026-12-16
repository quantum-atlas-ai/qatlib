/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DynamicProg24.MainResults.SourceModel
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.FixedPoint.OptimalFixedPoint

@[expose] public section

/-!
# Alternating partial-reflection circuit

[DynamicProg24], Appendix IV A alternates the target and previous-state
partial reflections. A phase pair places the target reflection first
in temporal order, so it is the rightmost factor of that pair's matrix.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DynamicProg24.MainResults

open Qatlib.Papers.DynamicProg24.MainResults (partialReflection)

variable {d : ℕ}

/-- The partial reflection of [DynamicProg24], Eq. (S73) is a unitary
phase gate whenever its defining matrix is an orthogonal projector. -/
theorem partial_unit (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsOrthogonalProjector P) (a : ℝ) :
    partialReflection a P ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  simpa [partialReflection, Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.markedPhase] using
    Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.markedPhase_unitary P hP (-a)

/-- The actual time-ordered circuit with two partial-reflection instructions
for each phase pair. The second entry in each pair is the target angle. -/
noncomputable def groverWord (P Q : Matrix (Fin d) (Fin d) ℂ) :
    List (ℝ × ℝ) → Circuit (Fin d)
  | [] => []
  | (a, b) :: tail =>
      Step.gate (partialReflection b Q) :: Step.gate (partialReflection a P) :: groverWord P Q tail

/-- The ordered product of partial reflections in Eq. (S72). -/
noncomputable def groverMat (P Q : Matrix (Fin d) (Fin d) ℂ) :
    List (ℝ × ℝ) → Matrix (Fin d) (Fin d) ℂ
  | [] => 1
  | (a, b) :: tail => groverMat P Q tail * (partialReflection a P * partialReflection b Q)

/-- Execution of the Eq. (S72) circuit yields its ordered unitary action on
each state, for any list of the source's phase pairs. -/
theorem grover_run (P Q : Matrix (Fin d) (Fin d) ℂ) (phases : List (ℝ × ℝ))
    (ψ : QState (Fin d)) :
    Run 1 (groverWord P Q phases) ψ = groverMat P Q phases *ᵥ ψ := by
  induction phases generalizing ψ with
  | nil => simp [groverWord, groverMat]
  | cons ab tail ih =>
    rcases ab with ⟨a, b⟩
    simp only [groverWord, groverMat, run_gate, ApplyGate]
    rw [ih, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- The alternating circuit uses exactly two partial-reflection instructions
per pair. Unitarity refers to each of these macro instructions. -/
theorem grover_gates (P Q : Matrix (Fin d) (Fin d) ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (phases : List (ℝ × ℝ)) :
    IsUnitaryCircuit (groverWord P Q phases) ∧ GateCount (groverWord P Q phases) = 2 * phases.length := by
  induction phases with
  | nil => exact ⟨isUnitaryCircuit_nil, rfl⟩
  | cons ab tail ih =>
    rcases ab with ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · simp only [groverWord, isUnitaryCircuit_gate]
      exact ⟨partial_unit Q hQ b, partial_unit P hP a, ih.1⟩
    · simp only [groverWord, GateCount, List.length_cons, ih.2]
      omega

end Qatlib.Papers.DynamicProg24.MainResults
