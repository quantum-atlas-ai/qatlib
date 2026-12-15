/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.WalkAlgorithms.Theorem4Quan
public import Qatlib.Concepts.Search.Walks.WalkSearch.QuantumAccess.SafeGroverNative
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjacency queries for third-vertex search

The collision-to-triangle reduction in [MagniezSanthaSzegedy2007], §4, searches for a
common neighbor of a returned triangle edge. The phase word uses the bit-valued adjacency
oracle of §2.1, routing the endpoint address and two response bits. It computes and uncomputes
both adjacency bits. Basis routing and the diagonal phase are counted as macro gates.

The search guarantee starts from a supplied edge of a triangle. It does not estimate the
cost or success probability of the preceding collision search.

[Fixed source, pp. 8–10](https://arxiv.org/pdf/quant-ph/0310134v3#page=8).
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.WalkSearch.WalkAlgorithms Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

namespace Qatlib.Papers.QTriangle03.MainResults

/-- The left and right adjacency addresses and two mod-two response registers. -/
abbrev EdgeSearchRegister (n : ℕ) := (Fin n × Fin n) × (ZMod 2 × ZMod 2)

/-- The mod-two encoding of an adjacency bit. -/
def adjacencyBit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The source oracle flips the first response bit and leaves the second bit as workspace. -/
def triangleAdjacencyOracle {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Matrix (EdgeSearchRegister n) (EdgeSearchRegister n) ℂ :=
  AddOracle (fun p : Fin n × Fin n => (adjacencyBit (adj p.1 p.2), 0))

/-- Swap the two candidate endpoints in the left address, and swap the response bits. -/
def thirdSearchRoute {n : ℕ} (t : Fin 2 → Fin n) : Equiv.Perm (EdgeSearchRegister n) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.swap (t 0) (t 1)) (Equiv.refl (Fin n)))
    (Equiv.prodComm (ZMod 2) (ZMod 2))

/-- Mark third vertices distinct from both endpoints whose two computed adjacency bits are set. -/
def thirdSearchSign {n : ℕ} (t : Fin 2 → Fin n) (p : EdgeSearchRegister n) : ℂ :=
  if p.1.2 ≠ t 0 ∧ p.1.2 ≠ t 1 ∧ p.2.1 = 1 ∧ p.2.2 = 1 then -1 else 1

/-- Compute the two adjacency bits, apply the mark, and uncompute both bits. -/
def thirdVertexPhaseWord {n : ℕ} (t : Fin 2 → Fin n) : Circuit (EdgeSearchRegister n) :=
  let route := Equiv.Perm.permMatrix ℂ (thirdSearchRoute t)
  [Step.query, Step.gate route, Step.query, Step.gate (Matrix.diagonal (thirdSearchSign t)),
    Step.query, Step.gate route, Step.query]

/-- Embed the candidate register with the left address at the first endpoint and both bits zero. -/
def liftThirdState {n : ℕ} (t : Fin 2 → Fin n) (ψ : QState (Fin n)) :
    QState (EdgeSearchRegister n) :=
  fun p => if p.1.1 = t 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 then ψ p.1.2 else 0

/-- Two applications of the same mod-two response translation cancel. -/
private theorem subtract_adjacency_twice (a : ZMod 2) (b : Bool) :
    a - adjacencyBit b - adjacencyBit b = a := by
  cases b <;> simp [adjacencyBit, sub_sub, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Four adjacency queries implement the third-vertex phase on any clean input state. The two
response bits and the left address are restored, and the word uses three non-query macros. -/
theorem third_vertex_phase_word_run {n : ℕ} (adj : Fin n → Fin n → Bool)
    (t : Fin 2 → Fin n) (ψ : QState (Fin n)) :
    Run (triangleAdjacencyOracle adj) (thirdVertexPhaseWord t) (liftThirdState t ψ) =
      liftThirdState t (fun w => (if walkThird adj t w then -1 else 1) * ψ w) ∧
    QueryCount (thirdVertexPhaseWord t) = 4 ∧ GateCount (thirdVertexPhaseWord t) = 3 := by
  refine ⟨?_, rfl, rfl⟩
  funext p
  obtain ⟨⟨u, w⟩, a, b⟩ := p
  have route (φ : QState (EdgeSearchRegister n)) (p : EdgeSearchRegister n) :
      ApplyGate (Equiv.Perm.permMatrix ℂ (thirdSearchRoute t)) φ p =
        φ ((Equiv.swap (t 0) (t 1) p.1.1, p.1.2), p.2.2, p.2.1) := by
    obtain ⟨⟨x, y⟩, j, k⟩ := p
    simp [ApplyGate, Matrix.permMatrix_mulVec, thirdSearchRoute]
  have oracle (φ : QState (EdgeSearchRegister n)) (p : EdgeSearchRegister n) :
      ApplyGate (triangleAdjacencyOracle adj) φ p =
        φ (p.1, p.2.1 - adjacencyBit (adj p.1.1 p.1.2), p.2.2) := by
    obtain ⟨⟨x, y⟩, j, k⟩ := p
    simp [triangleAdjacencyOracle, applyGate_addOracle]
  simp only [thirdVertexPhaseWord, run_query, run_gate, run_nil, oracle, route, applyGate_diagonal]
  by_cases hclean : u = t 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hclean
    cases h0 : adj (t 0) w <;> cases h1 : adj (t 1) w <;>
      simp [liftThirdState, thirdSearchSign, walkThird, h0, h1, adjacencyBit]
  · simp [liftThirdState, hclean, subtract_adjacency_twice]

/-- Read both endpoint-to-candidate edges following measurement, and count the answers read. -/
def thirdVertexValidation {n : ℕ} (adj : Fin n → Fin n → Bool) (t : Fin 2 → Fin n)
    (w : Fin n) : Bool × ℕ :=
  let replies := [t 0, t 1].map (fun v => adj v w)
  (decide (w ≠ t 0 ∧ w ≠ t 1) && replies.all id, replies.length)

/-- The two classical adjacency reads give exactly the third-vertex predicate and its charge. -/
theorem third_vertex_validation_exact {n : ℕ} (adj : Fin n → Fin n → Bool)
    (t : Fin 2 → Fin n) (w : Fin n) : thirdVertexValidation adj t w = (walkThird adj t w, 2) := by
  cases h0 : adj (t 0) w <;> cases h1 : adj (t 1) w <;>
    simp [thirdVertexValidation, walkThird, h0, h1]

/-- The additional adjacency queries after collision search, charging four per phase mark and
two per classical third-vertex validation. -/
def thirdVertexAdjacencyQueries {n : ℕ} (t : Fin 2 → Fin n) (tr : CappedSearchTrace (Fin n)) : ℕ :=
  QueryCount (thirdVertexPhaseWord t) * tr.phaseQueries + 2 * tr.validationQueries

/-- For a nonempty confidence schedule and a supplied triangle edge, safe Grover search returns
only real triangles and has failure probability at most `(n+1)^(-c)`. Each trace satisfies the
adjacency query bound for the compiled phase word and classical two-edge validation. -/
theorem third_vertex_readout_guarantee {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hl : ∀ v, adj v v = false) (t : Fin 2 → Fin n) (ht : triRel adj t = true)
    (c : ℕ) (hc : 0 < c) :
    let law := sourceSafeGroverLaw n (walkThird adj t) n c
    (∀ ψ, Run (triangleAdjacencyOracle adj) (thirdVertexPhaseWord t) (liftThirdState t ψ) =
      liftThirdState t (fun w => (if walkThird adj t w then -1 else 1) * ψ w)) ∧
    (∀ w, thirdVertexValidation adj t w = (walkThird adj t w, 2)) ∧
    (event law (fun tr => tr.result = none)).toReal ≤ ((n + 1 : ℕ) : ℝ) ^ (-(c : ℝ)) ∧
    ∀ tr ∈ law.support,
      thirdVertexAdjacencyQueries t tr ≤
        160 * (c + 1) * (Nat.log 2 (n + 1) + 2) * (Nat.sqrt (n + 1) + 1) ∧
      ∀ w, tr.result = some w → t 0 ≠ t 1 ∧ w ≠ t 0 ∧ w ≠ t 1 ∧
        adj (t 0) (t 1) = true ∧ adj (t 0) w = true ∧ adj (t 1) w = true := by
  dsimp only
  refine ⟨fun ψ => (third_vertex_phase_word_run adj t ψ).1, third_vertex_validation_exact adj t,
    ?_, ?_⟩
  · simpa only [max_self] using sourceSafeGroverLaw_confidence n (walkThird adj t) n c hc
      (walkThird_exists adj hl t ht)
  intro tr htr
  refine ⟨?_, ?_⟩
  · have hcost := (sourceSafeGroverLaw_actual_resources n (walkThird adj t) n c 3 tr htr).1
    calc
      thirdVertexAdjacencyQueries t tr ≤ (3 + 1) * (tr.phaseQueries + tr.validationQueries) := by
        rw [thirdVertexAdjacencyQueries, (third_vertex_phase_word_run adj t 0).2.1]
        omega
      _ ≤ _ := by
        simp only [max_self] at hcost
        convert hcost using 1
        ring
  · intro w hw
    have hw' := sourceSafeGroverLaw_sound n (walkThird adj t) n c tr htr w hw
    simp only [triRel, decide_eq_true_eq] at ht
    simp only [walkThird, decide_eq_true_eq] at hw'
    exact ⟨ht.1, hw'.1, hw'.2.1, ht.2.1, hw'.2.2.1, hw'.2.2.2⟩

end Qatlib.Papers.QTriangle03.MainResults
