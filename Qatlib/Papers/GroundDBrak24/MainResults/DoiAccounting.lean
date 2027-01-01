/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.DoiProgram
import Mathlib.Tactic.Ring

/-!
# CZ costs of unfolded double-bracket circuits

The three kinds of queries in [GroundDBrak24] have different per-call
costs. We count diagonal factors as well as the warm-start calls and
input-Hamiltonian evolutions. The counts are for full matrix products,
before merging diagonal factors or dropping a trailing state phase.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.DoiAccounting

open Qatlib.Concepts.CostModels.Reflection (count pair)
open BondCZ DoiProgram

variable {n : ℕ}

/-- Distinguish occurrences of the diagonal generator. -/
def isDiagonal : DoiInstruction → Bool
  | .diagonal _ _ => true
  | _ => false

/-- Number of formula nodes below a warm-start leaf expansion, over all
recursion levels. A level with `q` input calls makes `2q+1` copies. -/
def nodes (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (2*q+1) * nodes q k + 1

/-- The number of nodes is the finite geometric series, also at `q=0`. -/
theorem nodes_eq (q k : ℕ) : nodes q k = ∑ j ∈ Finset.range k, (2*q+1)^j := by
  induction k with
  | zero => simp [nodes]
  | succ k ih =>
    rw [nodes, ih, Finset.sum_range_succ', Finset.mul_sum, pow_zero]
    simp only [pow_succ']

private theorem diagonal_adjoint (w : List DoiInstruction) :
    (doiAdjoint w).countP isDiagonal = w.countP isDiagonal := by
  have h : isDiagonal ∘ DoiInstruction.adjoint = isDiagonal := by funext i; cases i <;> rfl
  rw [doiAdjoint, List.countP_map, h, List.countP_reverse]

/-- Each node introduces exactly `q+1` diagonal factors in the unmerged word. -/
theorem diagonal_step (w : List DoiInstruction) (k q : ℕ)
    (d : Fin (q+1) → ℝ) (h : Fin q → ℝ) :
    (doiGenStep w k q d h).countP isDiagonal = (2*q+1)*w.countP isDiagonal + (q+1) := by
  simp [doiGenStep, List.countP_flatten, List.map_ofFn, List.countP_append, List.countP_cons,
    diagonal_adjoint, isDiagonal, List.sum_ofFn]
  ring

/-- Exact input and diagonal occurrence counts with independently chosen
times at every step. -/
theorem evolution_counts (q k : ℕ) (d : ℕ → Fin (q+1) → ℝ) (h : ℕ → Fin q → ℝ) :
    (doiGenWord q d h k).countP isInputEvolution = q * nodes q k ∧
      (doiGenWord q d h k).countP isDiagonal = (q+1) * nodes q k := by
  induction k with
  | zero => simp [doiGenWord, isDiagonal, isInputEvolution, nodes]
  | succ k ih =>
    rw [doiGenWord, (doi_gen_step_counts _ _ _ _ _).2, diagonal_step, ih.1, ih.2, nodes]
    constructor <;> ring

/-- The price of a single evaluation in Eq. (45). The implementation and
the cost use precisely the same unrolled list. -/
theorem cz_cost (p : Setup n) (w : List DoiInstruction) :
    czCount (p.circuit w) = w.countP isWarm * count pair p.warm +
      w.countP isInputEvolution * p.inputCost + w.countP isDiagonal * (n * 2) := by
  rw [(p.circuit_spec w).2.1]
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases x <;> simp [Setup.cost, List.countP_cons, isWarm, isInputEvolution, isDiagonal] <;> ring

/-- For a fixed simulation layout the gate total is independent of all
signed durations and of the fields and couplings being optimized. -/
def evaluationCost (p : Setup n) (q k : ℕ) : ℕ :=
  (2*q+1)^k * count pair p.warm + q * nodes q k * p.inputCost +
    (q+1) * nodes q k * (n * 2)

/-- Exact total CZ instructions in a depth-`k` general unfolded word. -/
theorem evaluation_cost (p : Setup n) (q k : ℕ)
    (d : ℕ → Fin (q+1) → ℝ) (h : ℕ → Fin q → ℝ) :
    czCount (p.circuit (doiGenWord q d h k)) = evaluationCost p q k := by
  obtain ⟨hh,hd⟩ := evolution_counts q k d h
  rw [cz_cost, (doi_gen_word_counts _ _ _ _).1, hh, hd]
  rfl

/-- Exact total CZ instructions in the recursively expanded Eq. (25). -/
theorem higher_cost (p : Setup n) (r : ℕ → ℝ) (φ : ℝ) (k : ℕ) :
    czCount (p.circuit (doiHigherWord r φ k)) = evaluationCost p 2 k := by
  let d := fun j => ![r j * φ, -(r j * (φ + 1)), r j]
  let h := fun j => ![r j, -(r j * (1 - φ))]
  have hw : doiHigherWord r φ k = doiGenWord 2 d h k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [doiHigherWord, doiGenWord, ih]
      exact (doi_gen_higher_step _ _ _ _).symm
  rw [hw, evaluation_cost]

/-- Add the CZ gates of every optimizer evaluation to the training total.
Each trial may vary the site fields, couplings and all formula durations. -/
def totalCost (training : ℕ) (p : Setup n) (q k trials : ℕ)
    (B J : Fin trials → ℕ → Fin n → ℝ) (d : Fin trials → ℕ → Fin (q+1) → ℝ)
    (h : Fin trials → ℕ → Fin q → ℝ) : ℕ :=
  training + ∑ j, czCount ({p with B := B j, J := J j}.circuit (doiGenWord q (d j) (h j) k))

/-- Equation (45) for an actual family of emitted circuits. Their fixed
layout implies the common cost rather than requiring it as a hypothesis. -/
theorem total_cost_eq (training : ℕ) (p : Setup n) (q k trials : ℕ)
    (B J : Fin trials → ℕ → Fin n → ℝ) (d : Fin trials → ℕ → Fin (q+1) → ℝ)
    (h : Fin trials → ℕ → Fin q → ℝ) :
    totalCost training p q k trials B J d h = training + trials * evaluationCost p q k := by
  unfold totalCost
  congr 1
  calc
    _ = ∑ _ : Fin trials, evaluationCost p q k :=
      Finset.sum_congr rfl fun j _ =>
        evaluation_cost {p with B := B j, J := J j} q k (d j) (h j)
    _ = _ := by simp

end Qatlib.Papers.GroundDBrak24.MainResults.DoiAccounting
