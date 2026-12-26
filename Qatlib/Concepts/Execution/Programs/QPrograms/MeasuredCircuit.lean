/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramPOVM
public import QuantumInfo.Channels.Dual

@[expose] public section

/-!
# A query word between isometric input and a finite measurement

The input basis may differ from the working basis. This allows fixed
ancillas and mixed inputs. The output measurement may keep failures as
ordinary outcomes. The query and matrix gate counts refer to the word
between these two specified interfaces. Neither endpoint is assigned
a gate cost by default.

## Main statements

* `MeasuredCircuit.prob_eq` evaluates a mixed input using the final state.
* `MeasuredCircuit.law` gives nonnegative weights with unit sum.
* `Program.asMeasured_prob` preserves the probability of each decoded output.

The measurement rule follows [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

open Matrix
open scoped Matrix ComplexOrder
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

namespace Qatlib.Concepts.ProgramKit

namespace Effects

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

/-- Read the unconditioned weight of an outcome on a matrix input. -/
def mixed (P : POVM X I) (ρ : Matrix I I ℂ) (x : X) : ℝ :=
  (effect P x * ρ).trace.re

/-- The weights form a probability law on every positive matrix of unit trace. -/
theorem mixed_law (P : POVM X I) {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (h : ρ.trace = 1) :
    (∀ x, 0 ≤ mixed P ρ x) ∧ ∑ x, mixed P ρ x = 1 := by
  refine ⟨fun x => (Complex.nonneg_iff.mp ((positive P x).trace_mul_nonneg hρ)).1, ?_⟩
  unfold mixed
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, total, Matrix.one_mul, h]
  rfl

/-- Transport a finite measurement to the input space of an isometry. -/
def compress (P : POVM X J) (V : Matrix J I ℂ) (hV : Vᴴ * V = 1) : POVM X I :=
  assemble (fun x => Vᴴ * effect P x * V)
    (fun x => (positive P x).conjTranspose_mul_mul_same _) (by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, total, Matrix.mul_one, hV])

/-- Measuring the embedded state agrees with using the transported measurement. -/
theorem mixed_compress (P : POVM X J) (V : Matrix J I ℂ) (hV : Vᴴ * V = 1)
    (ρ : Matrix I I ℂ) (x : X) :
    mixed (compress P V hV) ρ x = mixed P (V * ρ * Vᴴ) x := by
  change (Vᴴ * effect P x * V * ρ).trace.re = _
  unfold mixed
  rw [Matrix.mul_assoc Vᴴ, Matrix.mul_assoc Vᴴ, Matrix.trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc]

end Effects

/-- A fixed input isometry, a coherent word and a terminal measurement.
The measurement is on the entire working register. -/
structure MeasuredCircuit (I J X : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] where
  input : Matrix J I ℂ
  isometry : inputᴴ * input = 1
  word : Circuit J
  unitary : IsUnitaryCircuit word
  readout : POVM X J

namespace MeasuredCircuit

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
  (p : MeasuredCircuit I J X) {U : Matrix J J ℂ}

/-- Oracle calls between input and measurement. -/
def queries : ℕ := QueryCount p.word

/-- Matrix gates between input and measurement. -/
def gates : ℕ := GateCount p.word

/-- Total length of this word. -/
theorem size : Size p.word = p.queries + p.gates :=
  (Program.mk p.word p.unitary id).size_eq_queries_add_gates

/-- The rectangular operator taking the input to the point of measurement. -/
noncomputable def evolution (U : Matrix J J ℂ) := Denote U p.word * p.input

/-- Coherent execution preserves the input inner product. -/
theorem evolution_isometry (hU : U ∈ Matrix.unitaryGroup J ℂ) :
    (p.evolution U)ᴴ * p.evolution U = 1 := by
  have h : (Denote U p.word)ᴴ * Denote U p.word = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (denote_unitary _ hU p.unitary)
  rw [evolution, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ p.input,
    h, Matrix.one_mul, p.isometry]

/-- A single POVM on the original input, including every outcome. -/
noncomputable def povm (hU : U ∈ Matrix.unitaryGroup J ℂ) : POVM X I :=
  Effects.compress p.readout (p.evolution U) (p.evolution_isometry hU)

/-- Unconditioned probability of the requested outcome. -/
noncomputable def prob (hU : U ∈ Matrix.unitaryGroup J ℂ) (ρ : Matrix I I ℂ) (x : X) :=
  Effects.mixed (p.povm hU) ρ x

/-- Evaluate the measurement after running the word on an embedded matrix. -/
theorem prob_eq (hU : U ∈ Matrix.unitaryGroup J ℂ) (ρ : Matrix I I ℂ) (x : X) :
    p.prob hU ρ x = Effects.mixed p.readout (p.evolution U * ρ * (p.evolution U)ᴴ) x :=
  Effects.mixed_compress _ _ _ _ _

/-- Every density matrix gives a normalized law. -/
theorem law (hU : U ∈ Matrix.unitaryGroup J ℂ) {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (h : ρ.trace = 1) :
    (∀ x, 0 ≤ p.prob hU ρ x) ∧ ∑ x, p.prob hU ρ x = 1 :=
  Effects.mixed_law _ hρ h

end MeasuredCircuit

namespace Program

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  (p : Program I X) {U : Matrix I I ℂ}

/-- Keep the original word and implement the decoder by its basis projectors. -/
def asMeasured : MeasuredCircuit I I X where
  input := 1
  isometry := by simp
  word := p.word
  unitary := p.unitary
  readout := Effects.assemble p.fiberProjector p.fiberProjector_pos p.sum_fiberProjector

/-- The original pure-state readout and both instruction counts are preserved. -/
theorem asMeasured_prob (hU : U ∈ Matrix.unitaryGroup I ℂ) (v : QState I) (x : X) :
    p.asMeasured.prob hU (vecMulVec v (star v)) x = p.prob U v x ∧
    p.asMeasured.queries = p.queries ∧ p.asMeasured.gates = p.gates := by
  refine ⟨?_, rfl, rfl⟩
  rw [MeasuredCircuit.prob_eq]
  change Effects.mixed p.asMeasured.readout
    (Denote U p.word * 1 * vecMulVec v (star v) * (Denote U p.word * 1)ᴴ) x = _
  rw [Matrix.mul_one, ← Effects.mixed_compress _ _ (Matrix.mem_unitaryGroup_iff'.mp
    (denote_unitary _ hU p.unitary))]
  exact congrArg Complex.re (p.povm_weight hU v x)

end Program
end Qatlib.Concepts.ProgramKit
