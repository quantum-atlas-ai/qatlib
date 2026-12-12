/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QuadChar00.MainResults.DummyTraceReadout
public import Qatlib.Papers.QuadChar00.MainResults.Theorem1ShiftedLegendre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Expected shifted-character queries

[QuadChar00], Section 4, Algorithm 3. The zero-flag branch stops after
the first shifted-character query. The other branch makes a second
query to erase the answer registers before the trace Fourier readout.
Algorithm 1 instead computes a shifted Legendre symbol on the prime-field
register, applies the sign as a phase (including the source's positive
phase at zero), and clears the response with a second call.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QuadChar00.QueryBudget

open Qatlib.Papers.QuadChar00.MainResults
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.HspRecovery.CyclicRecovery

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The mean of the executed branch counts, weighted by the measured zero-flag mass. -/
def expectedQueries (s : F) : ℝ :=
  let early := MeasureProb (Collapse (firstCharacterQuery s) (characterFlagEvent 0)) Finset.univ
  let initial := QueryCount ([Step.query] : Circuit (Option F × CharacterAnswer))
  let total := initial + QueryCount (eraseCharacterWord (F := F))
  early * (initial : ℝ) + (1 - early) * (total : ℝ)

/-- The actual two-branch algorithm has mean cost two minus its probability of early termination. -/
theorem expected_query_count (s : F) :
    expectedQueries s = 2 - ((Fintype.card F : ℝ) + 1)⁻¹ := by
  obtain ⟨hfirst, htotal, hprob, _⟩ := shifted_character_query_readout s
  simp only [expectedQueries]
  rw [hprob, htotal, hfirst]
  push_cast
  ring

/-- The same mean cost as a rational expression in the finite field size. -/
theorem expected_query_fraction (s : F) :
    expectedQueries s = (2 * (Fintype.card F : ℝ) + 1) / ((Fintype.card F : ℝ) + 1) := by
  rw [expected_query_count]
  have hq : (Fintype.card F : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hq]
  ring


/-- Algorithm 1 computes the character, applies its sign, and reverses the compute call. -/
def primePhaseWord (p : ℕ) : Circuit (ZMod p × CharacterAnswer) :=
  [Step.query, Step.gate (Matrix.diagonal fun z => if z.2.2 = 1 then -1 else 1), Step.query]

/-- The compute-and-erase word uses exactly two shifted queries, introduces the requested
sign phase, and returns both character response bits to zero. -/
theorem prime_phase_query (p : ℕ) [Fact p.Prime] [NeZero p] (s x : ZMod p)
    (z : CharacterAnswer) :
    QueryCount (primePhaseWord p) = 2 ∧
      Run (AddOracle (fun a => characterFlags (quadCharZMod p (a + s)))) (primePhaseWord p)
        (TensorState (Uniform (ZMod p)) (Ket 0)) (x, z) =
      if z = 0 then
        (if quadCharZMod p (x + s) = -1 then (-1 : ℂ) else 1) * Uniform (ZMod p) x else 0 := by
  refine ⟨rfl, ?_⟩
  let v := characterFlags (quadCharZMod p (x + s))
  have hcancel : ∀ z v : CharacterAnswer, z - v = v ↔ z = 0 := by decide
  have hclear : ∀ z v : CharacterAnswer, z - v - v = z := by decide
  simp only [primePhaseWord, run_query, run_gate, run_nil, applyGate_addOracle, applyGate_diagonal]
  change (if (z - v).2 = 1 then -1 else 1) *
    TensorState (Uniform (ZMod p)) (Ket 0) (x, z - v - v) = _
  rw [hclear]
  by_cases hz : z = 0
  · rw [(hcancel z v).2 hz, hz]
    by_cases hc : quadCharZMod p (x + s) = -1 <;>
      simp [v, characterFlags, hc, TensorState, Ket]
  · simp [TensorState, Ket, hz]

end Qatlib.Papers.QuadChar00.QueryBudget
