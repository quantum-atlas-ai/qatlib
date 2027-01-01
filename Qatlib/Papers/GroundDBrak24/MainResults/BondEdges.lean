/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.SegmentProgram

/-!
# XXZ bonds on lines and rings

Equations (46)–(48) of [GroundDBrak24] use a periodic chain. Its final
bond connects the last site to the first. Removing this bond gives an open
chain. The family of two-site matrices is also used to state a uniform
operator norm bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.BondEdges

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauli_unitary)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Papers.ManyBodySim96.MainResults (partitionLift_isHermitian)
open BondMatrices BondEmbedding BondProgram SegmentProgram

variable {n m : ℕ}

/-- Addresses of a physical bond. The order fixes the CNOT control. -/
structure Edge (n : ℕ) where
  /-- The control site. -/
  a : Fin n
  /-- The target site. -/
  b : Fin n
  /-- Controlled gates require distinct addresses. -/
  distinct : a ≠ b

/-- All `n−1` directed bonds of an open chain. -/
def lineEdge (n : ℕ) (i : Fin (n - 1)) : Edge n where
  a := ⟨i, by omega⟩
  b := ⟨i + 1, by omega⟩
  distinct := by simp [Fin.ext_iff]

/-- The periodic successor used for Eqs. (47) and (48). -/
def ringEdge (hn : 2 ≤ n) (i : Fin n) : Edge n where
  a := i
  b := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
  distinct := by
    split <;> rw [Ne, Fin.ext_iff] <;> dsimp <;> omega

/-- Place the XXZ matrix on the two sites, with identity on all spectators. -/
def Edge.term (e : Edge n) (Δ : ℝ) : RegOp n :=
  partitionLift (splitPair e.distinct) (xxz Δ)

/-- A single addressed Pauli product. The labels `0,1,2` denote `X,Y,Z`. -/
def Edge.component (e : Edge n) (k : Fin 3) : RegOp n :=
  wireGate n e.a (pauliBool k.succ) * wireGate n e.b (pauliBool k.succ)

/-- All three Pauli components of a bond have operator norm one. -/
theorem Edge.component_norm (e : Edge n) (k : Fin 3) : ‖e.component k‖ = 1 := by
  have h := (Matrix.unitaryGroup (Reg n) ℂ).mul_mem
    (wireGate_unitary n e.a _ (pauli_unitary k.succ))
    (wireGate_unitary n e.b _ (pauli_unitary k.succ))
  exact CStarRing.norm_of_mem_unitary h

/-- The register Hamiltonian has the displayed XXZ expansion. -/
theorem Edge.term_eq (e : Edge n) (Δ : ℝ) :
    e.term Δ = e.component 0 + e.component 1 + (Δ : ℂ) • e.component 2 :=
  pair_xxz e.distinct Δ

/-- Every bond in the segmented evolution is Hermitian. -/
theorem Edge.term_hermitian (e : Edge n) (Δ : ℝ) : (e.term Δ).IsHermitian :=
  partitionLift_isHermitian _ (xxz_hermitian Δ)

/-- Uniform bound on a single XXZ interaction. -/
theorem Edge.term_norm_le (e : Edge n) (Δ : ℝ) : ‖e.term Δ‖ ≤ 2 + |Δ| := by
  rw [e.term_eq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, e.component_norm, e.component_norm,
    e.component_norm, mul_one, one_add_one_eq_two]

/-- The full XXZ Hamiltonian for an indexed family of bonds. -/
def hamiltonian (E : Fin m → Edge n) (Δ : ℝ) : RegOp n :=
  ∑ i, (E i).term Δ

/-- The sum of the local interactions is Hermitian. -/
theorem hamiltonian_hermitian (E : Fin m → Edge n) (Δ : ℝ) :
    (hamiltonian E Δ).IsHermitian := by
  unfold hamiltonian IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (E i).term_hermitian Δ

/-- A line has `m=n−1` terms, a ring `m=n`. In the isotropic case the
bound reduces to three times the actual number of bonds. -/
theorem hamiltonian_norm_le (E : Fin m → Edge n) (Δ : ℝ) :
    ‖hamiltonian E Δ‖ ≤ m * (2 + |Δ|) := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => (E i).term_norm_le Δ)).trans_eq ?_
  simp [mul_add]

/-- Two edges whose supports are disjoint. -/
def Edge.Apart (e f : Edge n) : Prop :=
  e.a ≠ f.a ∧ e.a ≠ f.b ∧ e.b ≠ f.a ∧ e.b ≠ f.b

/-- Distinct sites make the two XXZ operators commute. -/
theorem Edge.Apart.commute {e f : Edge n} (h : e.Apart f) (Δ Δ' : ℝ) :
    Commute (e.term Δ) (f.term Δ') :=
  disjoint_xxz_commute e.distinct f.distinct h.1 h.2.1 h.2.2.1 h.2.2.2 Δ Δ'

/-- The actual addressed gate sequence for a bond. -/
def Edge.word (e : Edge n) (Δ t : ℝ) : List (ReflectionGate n) :=
  xxzWord e.a e.b Δ t

/-- The XXZ factor costs three CNOTs on the specified edge. -/
theorem Edge.word_spec (e : Edge n) (Δ t : ℝ) :
    Realizes (e.word Δ t) 3 (HamiltonianEvolution (e.term Δ) t) := by
  obtain ⟨hl, hc, _, he⟩ := xxz_execution e.distinct Δ t
  exact ⟨hl, hc, he⟩

end Qatlib.Papers.GroundDBrak24.MainResults.BondEdges
