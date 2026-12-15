/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.ResponseBound.AdaptiveBound.RecordResponse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Fixed query words and a variable-query separation

A fixed word is a list of gates and forward queries followed by a query-free
readout. It embeds into the observed-circuit model with its ordinary query count.
For identity-versus-bit-flip access on one qubit, an initial measurement can select
a branch of Born mass one quarter on which to query. A bounded signed payoff of
the final record gives exactly the same two target means as a one-query fixed word.
Any fixed word with error strictly below one quarter must make at least one query.
This separation concerns expected queries for a target mean and both constructions
have worst-case query budget one.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.ResponseBound.AdaptiveBound

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*}

/-- Execute a list of gates and oracle calls before invoking the readout circuit. -/
def fixedWordCircuit (word : List (Step I)) (readout : ObservedCircuit I) :
    ObservedCircuit I :=
  word.foldr ObservedCircuit.step readout

/-- The number of oracle calls made by the fixed portion of a circuit. -/
def fixedWordQueries (word : List (Step I)) : ℕ :=
  (word.filter fun s => match s with | .gate _ => false | .query => true).length

/-- The fixed prefix adds precisely its query count to the structural readout budget. -/
theorem fixed_word_budget (word : List (Step I)) (readout : ObservedCircuit I) :
    observedQueryBudget (fixedWordCircuit word readout) =
      fixedWordQueries word + observedQueryBudget readout := by
  induction word with
  | nil => simp [fixedWordCircuit, fixedWordQueries]
  | cons s word ih =>
    cases s <;>
      simp [fixedWordCircuit, fixedWordQueries, observedQueryBudget] at ih ⊢ <;> omega

namespace BitFlip

/-- The bit flip on a single qubit. -/
def bitFlipMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The bit flip is unitary. -/
theorem bit_flip_unitary : bitFlipMatrix ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff'.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlipMatrix, star_eq_conjTranspose, conjTranspose_apply, mul_apply, Fin.sum_univ_two,
      one_apply]

/-- The hidden bit selects either the identity or a bit flip. -/
def access : UnitaryAccess Bool 2
  | false => 1
  | true => ⟨bitFlipMatrix, bit_flip_unitary⟩

/-- The identity and bit-flip access operators have positive operator norm distance. -/
theorem access_distance_pos : 0 < ‖(access true : Matrix (Fin 2) (Fin 2) ℂ) - access false‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [access, bitFlipMatrix, Matrix.sub_apply, one_apply] at hentry

/-- The input qubit occupies basis state one with probability one quarter. -/
noncomputable def preparation : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]

/-- The preparation is a positive semidefinite mixture of two basis states. -/
theorem preparation_posSemidef : preparation.PosSemidef := by
  rw [preparation, posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 3 / 4)
  · exact Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- The two preparation weights sum to one. -/
theorem preparation_trace : (trace preparation).re = 1 := by
  norm_num [preparation, trace, Fin.sum_univ_two]

/-- The projector onto the second computational basis state. -/
def secondProjector : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- The second-basis-state projector is Hermitian and idempotent. -/
private theorem second_orthogonal : IsOrthogonalProjector secondProjector := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [secondProjector, mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [secondProjector, star_eq_conjTranspose, conjTranspose_apply]

/-- Read out the computational basis bit and halt. -/
def basisReadout : ObservedCircuit (Fin 2) :=
  .project secondProjector (.halt false) (.halt true)

/-- Stop on initial outcome zero and query only on initial outcome one. -/
def adaptive : ObservedCircuit (Fin 2) :=
  .project secondProjector (.halt false) (.step .query basisReadout)

/-- A single unconditional query followed by a basis measurement. -/
def fixed : ObservedCircuit (Fin 2) := fixedWordCircuit [.query] basisReadout

/-- A decoder taking values zero and ±1. The queried branch reports +1 on a flip. -/
def adaptivePayoff (record : List (ℕ × ℕ)) : ℝ :=
  if record = [(2, 1), (2, 0)] then 1 else
    if record = [(2, 1), (2, 1)] then -1 else 0

/-- A signed decoder for the fixed word's basis measurement. -/
noncomputable def fixedPayoff (record : List (ℕ × ℕ)) : ℝ :=
  if record = [(2, 1)] then 1 / 2 else -(1 / 2)

/-- The target means encode the hidden bit at separation one half. -/
noncomputable def target (x : Bool) : ℝ := if x then 1 / 4 else -(1 / 4)

/-- The adaptive payoff is bounded by one on every record. -/
theorem adaptive_payoff_norm (h : List (ℕ × ℕ)) : ‖adaptivePayoff h‖ ≤ 1 := by
  unfold adaptivePayoff
  split
  · simp
  · split <;> simp

/-- The fixed payoff is bounded by one on every record. -/
theorem fixed_payoff_norm (h : List (ℕ × ℕ)) : ‖fixedPayoff h‖ ≤ 1 := by
  unfold fixedPayoff
  split <;> norm_num [Real.norm_eq_abs]

/-- The adaptive circuit uses only valid projective measurements and queries. -/
theorem adaptive_well_formed : observedWellFormed adaptive :=
  ⟨second_orthogonal, trivial, second_orthogonal, trivial, trivial⟩

/-- The fixed circuit uses a valid projective measurement. -/
theorem fixed_well_formed : observedWellFormed fixed :=
  ⟨second_orthogonal, trivial, trivial⟩

/-- Both circuits have worst-case budget one. -/
theorem budgets : observedQueryBudget adaptive = 1 ∧ observedQueryBudget fixed = 1 :=
  ⟨rfl, rfl⟩

/-- The oracle identity branch preserves the preparation, while the flip interchanges its weights.
Direct summation of the decoded terminal branches gives the target response in either case. -/
theorem responses (x : Bool) :
    recordResponse (access x) adaptive preparation adaptivePayoff = target x ∧
      recordResponse (access x) fixed preparation fixedPayoff = target x := by
  cases x <;> constructor <;>
    norm_num [recordResponse, adaptive, fixed, fixedWordCircuit, basisReadout, access,
      bitFlipMatrix, secondProjector, Function.comp_def,
      preparation, adaptivePayoff, fixedPayoff, target, observedMixedTraces, mixedMass,
      conjBranch_apply, trace, Fin.sum_univ_two, mul_apply, conjTranspose_apply, Matrix.sub_apply,
      one_apply, diagonal_apply, smul_eq_mul, vecMul_apply_eq_sum]

/-- The first measurement reaches the single-query continuation with mass one quarter.
The fixed circuit spends one query on all of its input mass. -/
theorem expected_costs (x : Bool) :
    mixedExpectedQueries (access x) adaptive preparation = 1 / 4 ∧
      mixedExpectedQueries (access x) fixed preparation = 1 := by
  have hread (m : Matrix (Fin 2) (Fin 2) ℂ) :
      mixedExpectedQueries (access x) basisReadout m = 0 := by
    rw [basisReadout, amplitude_expected_queries_project]
    simp [amplitude_expected_queries_halt]
  have hcost (m : Matrix (Fin 2) (Fin 2) ℂ) :
      mixedExpectedQueries (access x) (.step .query basisReadout) m = (trace m).re := by
    have hwf : observedWellFormed basisReadout := ⟨second_orthogonal, trivial, trivial⟩
    rw [amplitude_expected_queries_query _ (access x).property basisReadout hwf, hread, add_zero]
  constructor
  · rw [adaptive, amplitude_expected_queries_project, amplitude_expected_queries_halt,
      hcost, zero_add]
    norm_num [secondProjector, preparation, conjBranch_apply, trace, Fin.sum_univ_two, mul_apply,
      conjTranspose_apply, diagonal_apply, vecMul_apply_eq_sum]
  · simpa [fixed, fixedWordCircuit] using (hcost _).trans preparation_trace

/-- Every accurate fixed word followed by a query-free readout uses at least one query.
At zero queries the two target values require worst-input error at least one quarter. -/
theorem fixed_word_queries_pos
    (word : List (Step (Fin 2))) (tail : ObservedCircuit (Fin 2))
    (htail : observedQueryBudget tail = 0)
    (hP : observedWellFormed (fixedWordCircuit word tail))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htrace : (trace ρ).re = 1)
    (payoff : List (ℕ × ℕ) → ℝ) {R ε : ℝ} (hR : 0 < R)
    (hp : ∀ h, ‖payoff h‖ ≤ R) (hε : ε < 1 / 4)
    (herror : ∀ x, ‖recordResponse (access x) (fixedWordCircuit word tail) ρ payoff -
      target x‖ ≤ ε) :
    1 ≤ fixedWordQueries word := by
  by_contra! h
  have hT : observedQueryBudget (fixedWordCircuit word tail) ≤ 0 := by
    rw [fixed_word_budget, htail]
    omega
  have hg := target_gap_le_error_add_budget access target (fixedWordCircuit word tail)
    hP ρ hρ htrace payoff hR hp hT herror true false
  norm_num [target, Real.norm_eq_abs] at hg
  linarith

end BitFlip

end Qatlib.Concepts.ResponseBound.AdaptiveBound
