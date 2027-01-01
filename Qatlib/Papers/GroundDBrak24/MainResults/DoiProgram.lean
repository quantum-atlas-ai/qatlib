/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.ParityLayers
public import Qatlib.Papers.GroundDBrak24.MainResults.DiagonalIsing
public import Qatlib.Papers.GroundDBrak24.MainResults.DoiQueryCounts
import Mathlib.Tactic.Ring

/-!
# Compiling the unfolded DB-DOI word

The signed words of Eqs. (17), (22) and (25) in [GroundDBrak24] are
matrix products. We compile them in reverse chronological order with the
existing warm-start circuit or its adjoint, the exact site-dependent
diagonal generator, and segmented evolutions of the periodic XXZ model.
The source uses positive exponents, hence the negated physical durations.
The error below is with respect to this ideal product formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.DoiProgram

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_mul_sub_mul_le)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection (count pair count_append)
open SegmentProgram BondEdges BondCZ RegisterTrotter ChainProgram ParityLayers DiagonalIsing

variable {n : ℕ}

/-- The two segment orderings in Eqs. (49) and (50). -/
inductive FormulaOrder where
  | first
  | symmetric

/-- Physical inputs to the unfolded word on an even ring. -/
structure Setup (n : ℕ) where
  /-- There are at least two sites. -/
  width : 2 ≤ n
  /-- The two matching sweeps are available. -/
  even : Even n
  /-- A legal gate table for the initial state preparation. -/
  warm : List (ReflectionGate n)
  /-- The preparation contains only unitary gates on valid addresses. -/
  legal : reflectionLegal warm
  /-- Anisotropy of the input Hamiltonian. -/
  Δ : ℝ
  /-- Local diagonal field at each optimization step. -/
  B : ℕ → Fin n → ℝ
  /-- Nearest-neighbor interaction at each optimization step. -/
  J : ℕ → Fin n → ℝ
  /-- The chosen product formula. -/
  order : FormulaOrder
  /-- Number of segments per input-Hamiltonian evolution. -/
  M : ℕ
  /-- The segmented error bound requires a positive count. -/
  positive : 0 < M

namespace Setup

variable (p : Setup n)

/-- The input XXZ model. -/
def H : RegOp n := hamiltonian (ringEdge p.width) p.Δ

/-- The generator at step `k` has independent field and interaction coefficients. -/
def D (k : ℕ) : RegOp n := generator (ringEdge p.width) (p.B k) (p.J k)

/-- The original matrix semantics of an instruction for this physical instance. -/
def ideal : DoiInstruction → RegOp n :=
  doiInstrMatrix (reflectionProgramMatrix p.warm) p.H p.D

/-- Program for a single occurrence in an unfolded word. -/
def gates : DoiInstruction → List (ReflectionGate n)
  | .warm false => p.warm
  | .warm true => reflectionAdjoint p.warm
  | .diagonal k t => isingWord (ringEdge p.width) (p.B k) (p.J k) (-t)
  | .inputEvolution t =>
    compile .fused p.Δ (match p.order with
      | .first => firstPlan (ringEdge p.width) (-t) p.M
      | .symmetric => secondPlan (ringEdge p.width) (-t) p.M)

/-- Pair count per use of the input Hamiltonian. -/
def inputCost : ℕ :=
  match p.order with
  | .first => p.M * (n * 3)
  | .symmetric => p.M * (3 * (n/2) * 3)

/-- Cost of the actual piece of the program for a query of each kind. -/
def cost : DoiInstruction → ℕ
  | .warm _ => count pair p.warm
  | .diagonal _ _ => n * 2
  | .inputEvolution _ => p.inputCost

/-- Only the input evolution contributes simulation error. -/
def loss : DoiInstruction → ℝ
  | .inputEvolution t =>
    let E := ringEdge p.width
    match p.order with
    | .first => t^2 / (2*p.M) * commutatorSum (fun i => (E i).term p.Δ)
    | .symmetric => (|t|^3 / (p.M : ℝ)^2) *
        strangConstant (hamiltonian (oddLayer E) p.Δ) (hamiltonian (evenLayer E) p.Δ)
  | _ => 0

private theorem adjoint_pairs (gs : List (ReflectionGate n)) :
    count pair (reflectionAdjoint gs) = count pair gs := by
  have h : pair ∘ (@reflectionGateAdjoint n) = pair := by
    funext g
    rcases g with ⟨i,A⟩ | ⟨a,b⟩ <;> rfl
  simp [count, reflectionAdjoint, h]

/-- For each occurrence the gate count and approximation guarantee hold
for the very same physical implementation. -/
theorem instruction_spec (x : DoiInstruction) :
    reflectionLegal (p.gates x) ∧ count pair (p.gates x) = p.cost x ∧
    ‖reflectionProgramMatrix (p.gates x) - p.ideal x‖ ≤ p.loss x := by
  cases x with
  | warm inv =>
    cases inv
    · exact ⟨p.legal, rfl, by simp [gates, ideal, doiInstrMatrix, loss]⟩
    · refine ⟨reflectionAdjoint_legal _ p.legal, adjoint_pairs _, ?_⟩
      simp [gates, ideal, doiInstrMatrix, loss, reflectionAdjoint_matrix _ p.legal]
  | diagonal k t =>
    have h := ising_execution (ringEdge p.width) (p.B k) (p.J k) (-t)
    exact ⟨h.1,h.2.1,by simp [gates, ideal, doiInstrMatrix, D, loss, h.2.2]⟩
  | inputEvolution t =>
    let E := ringEdge p.width
    cases ho : p.order with
    | first =>
      have h := first_execution .fused E p.Δ (-t) p.M
      simp only [gates, cost, inputCost, ideal, doiInstrMatrix, loss, ho]
      refine ⟨h.1, h.2.1, ?_⟩
      simpa only [neg_sq, H, E] using first_error .fused E p.Δ (-t) p.M p.positive
    | symmetric =>
      have hm := ring_matchings p.width p.even
      have h := second_execution .fused E hm p.Δ (-t) p.M
      simp only [gates, cost, inputCost, ideal, doiInstrMatrix, loss, ho]
      refine ⟨h.1, h.2.1.trans ?_, ?_⟩
      · obtain ⟨k,hk⟩ := p.even
        rw [show 2*((n+1)/2)+n/2 = 3*(n/2) by omega]
        rfl
      · simpa only [abs_neg, H, E] using second_error .fused E hm p.Δ (-t) p.M p.positive

/-- The exact operator at each source occurrence is unitary. -/
theorem ideal_unitary (x : DoiInstruction) :
    p.ideal x ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases x with
  | warm inv =>
    cases inv
    · exact reflectionProgramMatrix_unitary _ p.legal
    · have h := reflectionProgramMatrix_unitary _ (reflectionAdjoint_legal _ p.legal)
      rw [reflectionAdjoint_matrix _ p.legal] at h
      exact h
  | inputEvolution t =>
    exact hamiltonianEvolution_unitary (hamiltonian_hermitian _ _) (-t)
  | diagonal k t =>
    exact hamiltonianEvolution_unitary (generator_hermitian _ _ _) (-t)

/-- Execute the rightmost matrix factor first. -/
def lower (w : List DoiInstruction) : List (ReflectionGate n) :=
  w.reverse.flatMap p.gates

/-- A full compilation into site gates and CZ, with no eliminated occurrences. -/
def circuit (w : List DoiInstruction) : List (Instruction n) :=
  translate (p.lower w)

/-- The signed gate list counts and approximates the source word with
only an additive accumulation of the input simulation errors. -/
theorem lower_spec (w : List DoiInstruction) :
    reflectionLegal (p.lower w) ∧ count pair (p.lower w) = (w.map p.cost).sum ∧
    ‖reflectionProgramMatrix (p.lower w) - (w.map p.ideal).prod‖ ≤ (w.map p.loss).sum := by
  induction w with
  | nil => simp [lower, reflectionLegal, count, reflectionProgramMatrix]
  | cons x w ih =>
    obtain ⟨hxl, hxc, hxe⟩ := p.instruction_spec x
    have hc : p.lower (x :: w) = p.lower w ++ p.gates x := by simp [lower]
    rw [hc, reflectionLegal_append, count_append, hxc, ih.2.1, List.map_cons,
      List.sum_cons, Nat.add_comm, reflectionProgramMatrix_append, List.map_cons,
      List.prod_cons, List.map_cons, List.sum_cons]
    refine ⟨⟨ih.1,hxl⟩,rfl,?_⟩
    refine (l2_norm_mul_sub_mul_le _ _ _ _).trans ?_
    rw [CStarRing.norm_of_mem_unitary (reflectionProgramMatrix_unitary _ ih.1),
      CStarRing.norm_of_mem_unitary (p.ideal_unitary x), mul_one, one_mul]
    exact add_le_add hxe ih.2.2

/-- The literal CZ program realizes the same guarantee as the CNOT
circuit. It uses the stated signed times even on adjointed occurrences. -/
theorem circuit_spec (w : List DoiInstruction) :
    (∀ g ∈ p.circuit w, Legal g) ∧ czCount (p.circuit w) = (w.map p.cost).sum ∧
    ‖program (p.circuit w) - (w.map p.ideal).prod‖ ≤ (w.map p.loss).sum := by
  obtain ⟨hl,hc,he⟩ := p.lower_spec w
  obtain ⟨hl', he', hc', _⟩ := translate_spec hl
  exact ⟨hl', hc'.trans hc, by rw [circuit, he']; exact he⟩

end Setup

end Qatlib.Papers.GroundDBrak24.MainResults.DoiProgram
