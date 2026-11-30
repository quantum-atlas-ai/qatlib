/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QueryModelSpace.SpaceTransport.AdaptiveBounds
import Qatlib.Concepts.QueryModelSpace.SpaceTransport.HybridDistance
import Qatlib.Foundations.InstrumentCore.Measurement.MeasurementLaws

/-!
# Clean-space query regression

A one-bit oracle is queried in a two-dimensional clean workspace. The two inputs induce
opposite deterministic outcomes, while the lifted word, compiled acceptance polynomial
and nonzero adversary witness can all be consumed through ordinary module imports.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.CleanQuerySpaceTransport

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryModelSpace.SpaceTransport

private abbrev Base := Fin 1 × Bool
private abbrev Work := Fin 2

/-- A fixed bit flip precedes the unknown oracle query. -/
private noncomputable def word : Circuit Base := [.gate (BitOracleOn fun _ => true), .query]

/-- Acceptance reads the true answer with the workspace still in its clean sector. -/
private def answerEvent : Finset (Base × Work) := {((0, true), 1)}

/-- The observed program projects onto the answer bit after the query. -/
private noncomputable def program : ObservedCircuit (Base × Work) :=
  .step (.gate (TensorGate (BitOracleOn fun _ => true) (1 : Matrix Work Work ℂ)))
    (.step .query (.project (Projector answerEvent) (.halt false) (.halt true)))

/-- The single oracle instruction lies on both projective branches. -/
private theorem program_depth : observedQueryDepth program = 1 := rfl

/-- The answer bit starts at one and the fixed flip clears it before the query. -/
private def init : QState Base := Ket (0, true)

/-- The oracle input is the bit being computed. -/
private def input (b : Bool) : Fin 1 → Bool := fun _ => b

/-- The word's sole fixed gate is unitary. -/
private theorem word_unitary : IsUnitaryCircuit word := by
  exact (isUnitaryCircuit_gate _ _).mpr ⟨bitOracleOn_unitary _,
    (isUnitaryCircuit_query _).mpr isUnitaryCircuit_nil⟩

/-- The bit-dependent output states are distinct basis kets. -/
private theorem word_run (b : Bool) :
    Run (BitOracleOn (input b)) word init = Ket (0, b) := by
  rw [word, run_gate, init, applyGate_bitOracleOn_ket]
  simpa [input] using run_query_bitOracleOn_ket (input b) 0 false

/-- On a basis ket, the probability of a basis event is its indicator at that ket. -/
private theorem basis_event {H : Type} [Fintype H] [DecidableEq H] (k : H) (E : Finset H) :
    MeasureProb (Ket k) E = if k ∈ E then 1 else 0 := by
  classical
  simp [MeasureProb, bornProb_ket]

/-- The observed measurement is well formed. -/
private theorem program_wellFormed : observedWellFormed program :=
  ⟨tensorGate_unitary (bitOracleOn_unitary _) (Submonoid.one_mem _),
    projector_isOrthogonalProjector answerEvent, trivial, trivial⟩

/-- The observed acceptance is zero on false and one on true, on the actual clean input. -/
private theorem program_acceptance (b : Bool) :
    observedAcceptance (workspaceBitOracle (W := Work) (input b)) program
      (TensorState init (Ket (1 : Work))) = if b then 1 else 0 := by
  let O := TensorGate (BitOracleOn (input b)) (1 : Matrix Work Work ℂ)
  let ψ := TensorState init (Ket (1 : Work))
  have hread : observedAcceptance O program ψ =
      MeasureProb (Run O (LiftCircuitTo Work word) ψ) answerEvent := by
    simp [observedAcceptance, observedTraces, program, word, LiftCircuitTo, Run, measureProb_collapse]
  change observedAcceptance O program ψ = _
  rw [hread]
  dsimp only [O, ψ]
  rw [run_liftCircuitTo_liftedOracle, word_run, tensorState_ket_ket]
  cases b <;> simp [basis_event, answerEvent]

/-- The two diagonal effects read the answer bit. -/
private def readout (y : Bool) : Matrix Base Base ℂ :=
  Matrix.diagonal fun i => if i.2 = y then 1 else 0

/-- The two effects are positive and add to the identity. -/
private theorem readout_isPovm : IsPovm readout := by
  refine ⟨fun y => Matrix.PosSemidef.diagonal (fun i => ?_), ?_⟩
  · by_cases h : i.2 = y <;> simp [h]
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      cases hb : i.2 <;> simp [Matrix.sum_apply, Fintype.univ_bool, readout, hb]
    · simp [Matrix.sum_apply, Fintype.univ_bool, readout, h]

/-- The answer-bit readout reports the bit of a basis state with certainty. -/
private theorem readout_ket (b y : Bool) :
    povmProb readout y (Ket (0, b)) = if b = y then 1 else 0 := by
  have h : readout y *ᵥ Ket (0, b) = if b = y then Ket (0, b) else 0 := by
    funext i
    by_cases hi : i = (0, b)
    · subst i
      by_cases hy : b = y <;>
        simp [readout, Matrix.mulVec_diagonal, Qatlib.Foundations.PureStateMath.Ket, hy]
    · by_cases hy : b = y
      · subst y
        simp [readout, Matrix.mulVec_diagonal, Qatlib.Foundations.PureStateMath.Ket, hi]
      · simp [readout, Matrix.mulVec_diagonal, Qatlib.Foundations.PureStateMath.Ket, hi, hy]
  rw [povmProb, h]
  split_ifs
  · simp [inner_ket_ket]
  · simp [inner_apply]

/-- The clean lift keeps the query and fixed gate, and preserves both nontrivial label outcomes. -/
example :
    QueryCount (LiftCircuitTo Work word) = 1 ∧ GateCount (LiftCircuitTo Work word) = 1 ∧
    ∀ b y, povmProb (spectatorPovm Work readout) y
      (Run (TensorGate (BitOracleOn (input b)) (1 : Matrix Work Work ℂ))
        (LiftCircuitTo Work word) (TensorState init (Ket (1 : Work)))) =
      if b = y then 1 else 0 := by
  have h := clean_padding_preserves_run (fun b => BitOracleOn (input b))
    word init (1 : Work) word_unitary (normalized_ket _) readout_isPovm
  refine ⟨h.2.2.2.1, h.2.2.2.2.1, fun b y => ?_⟩
  rw [(h.2.2.2.2.2 b).2 y, word_run, readout_ket]

/-- The half trace norm between the two deterministic output states is positive and
unchanged when both basis projectors are embedded in the clean sector. -/
example :
    let ρ : Matrix Base Base ℂ := Matrix.single (0, false) (0, false) 1
    let σ : Matrix Base Base ℂ := Matrix.single (0, true) (0, true) 1
    let E := cleanInclusion (I := Base) (1 : Work)
    let d := Matrix.traceNorm (ρ - σ) / 2
    0 < d ∧ Matrix.traceNorm (E * ρ * Eᴴ - E * σ * Eᴴ) / 2 = d := by
  dsimp only
  constructor
  · apply div_pos _ (by norm_num)
    apply lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
    intro hzero
    have hmat := (Matrix.traceNorm_zero_iff _).mp hzero.symm
    have hentry := congrArg (fun M : Matrix Base Base ℂ => M (0, false) (0, false)) hmat
    simp at hentry
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, cleanInclusion_trace_norm]

/-- The coherent distance theorem applies to the two distinct bit oracles. -/
example :
    ‖toEuclidean_fromVec (Run (TensorGate (BitOracleOn (input false)) (1 : Matrix Work Work ℂ))
          (LiftCircuitTo Work word) (TensorState init (Ket (1 : Work)))) -
      toEuclidean_fromVec (Run (TensorGate (BitOracleOn (input true)) (1 : Matrix Work Work ℂ))
          (LiftCircuitTo Work word) (TensorState init (Ket (1 : Work))))‖
      ≤ ‖BitOracleOn (input false) - BitOracleOn (input true)‖ := by
  simpa only [queryCount_liftCircuitTo, show QueryCount word = 1 from rfl, Nat.cast_one, one_mul]
    using clean_workspace_hybrid_distance _ _ (bitOracleOn_unitary _) (bitOracleOn_unitary _)
      (LiftCircuitTo Work word) (isUnitaryCircuit_liftCircuitTo word_unitary)
      init (normalized_ket _) (1 : Work)

/-- The compiled one-query word yields a polynomial that separates the two actual inputs. -/
example : ∃ p : MvPolynomial (Fin 1) ℝ, p.totalDegree ≤ 2 ∧
    MvPolynomial.eval (fun _ => 0) p = 0 ∧ MvPolynomial.eval (fun _ => 1) p = 1 := by
  obtain ⟨R, C, _, _, hcost, hd, _, _, hr⟩ :=
    clean_adaptive_compilation (by decide) program program_wellFormed init (normalized_ket _) (1 : Work)
  have hc : QueryCount C = 1 := hcost.trans program_depth
  refine ⟨_, by simpa only [hc, mul_one] using hd, ?_, ?_⟩
  · exact (hr (input false)).1.trans ((hr (input false)).2.trans (program_acceptance false))
  · exact (hr (input true)).1.trans ((hr (input true)).2.trans (program_acceptance true))

/-- Parity on the one-bit cube rules out a zero-query implementation of the observed law. -/
example : 1 ≤ observedQueryDepth program := by
  have hd := clean_adaptive_polynomial_lower_bound (by decide) (fun f : Fin 1 → Bool => f)
    (fun f => f 0) program program_wellFormed init (normalized_ket _) (1 : Work) (1 / 3) 1
    (fun p hp => by
      have h := parity_boolean_approximation_degree p (fun f => by
        have hf : Finset.univ.filter (fun i => f i = true) =
            if f 0 then {0} else ∅ := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          cases hb : f 0 <;> simp [hb]
        rw [hf]
        cases hb : f 0 <;> simpa [hb] using hp f)
      simpa using h)
    (fun f => by
      have hf : f = input (f 0) := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        simp [hi, input]
      have hh := program_acceptance (f 0)
      rw [← hf] at hh
      rw [hh, sub_self, abs_zero]
      norm_num)
  omega

/-- The signed adversary witness has weight minus one on the two cross-output pairs. -/
private def witness : Matrix Bool Bool ℂ := Matrix.of fun x y => if x = y then 0 else -1

/-- The nonzero witness gives a strictly positive lower-bound numerator at zero error. -/
example : 0 < ‖witness‖ ∧ ‖witness‖ ≤ 2 * advFilterBound input witness := by
  refine ⟨norm_pos_iff.mpr (fun h => by
    have h' := congrFun (congrFun h false) true
    simp [witness] at h'), ?_⟩
  have hΓ : witness.IsHermitian := by
    change witnessᴴ = witness
    ext x y
    cases x <;> cases y <;> simp [witness]
  have h := clean_adaptive_negative_adversary_lower_bound (by decide) input id witness hΓ
    (fun x y h => by simp [witness, show x = y from h])
    program program_wellFormed init (normalized_ket _) (1 : Work) 0 le_rfl (by norm_num)
    (fun x => by cases x <;> simp [program_acceptance])
  simpa [program_depth] using h

#print axioms cleanInclusion_euclidean_norm
#print axioms cleanInclusion_trace_norm
#print axioms clean_padding_preserves_run
#print axioms clean_workspace_queries_ge_of_separation
#print axioms clean_adaptive_compilation
#print axioms clean_adaptive_polynomial_lower_bound
#print axioms clean_adaptive_negative_adversary_lower_bound

end QatlibTests.CleanQuerySpaceTransport
