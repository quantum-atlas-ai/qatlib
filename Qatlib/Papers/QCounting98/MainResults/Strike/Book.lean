/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Strike.Collect
public import Qatlib.Papers.QCounting98.MainResults.Search.Evaluations

@[expose] public section

/-!
# A store of one address register per solution already found
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

open Finset hiding pi
variable {F : X → Bool} {L Y : Finset X} {x : X}

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery

/-- The store after `r` successful insertions has `r` address registers. -/
abbrev Store (X : Type) (r : ℕ) := Fin r → X

/-- An ordering is chosen solely from the previously measured addresses. -/
def entries (L : Finset X) : Store X L.card :=
  fun i => ((Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm i).val

/-- Basis predicate for an address occurring in the store. -/
def present {r : ℕ} (p : X × Store X r) : Bool :=
  decide (∃ i, p.2 i = p.1)

omit [Fintype X] [Nonempty X] in
/-- The memory test on a stored basis vector is precisely set membership. -/
theorem membership (x : X) (L : Finset X) :
    present (x, entries L) = true ↔ x ∈ L := by
  rw [present, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    change entries L i = x at hi
    rw [← hi]
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm i).property
  · intro hx
    exact ⟨Fintype.equivFinOfCardEq (Fintype.card_coe L) ⟨x,hx⟩,
      by simp only [entries, Equiv.symm_apply_apply]⟩

omit [Nonempty X] in
/-- Since only verified solutions are stored, toggling the original answer
on every stored address gives exactly the residual predicate. -/
theorem toggle (hL : L ⊆ sourceMarked F) (x : X) :
    (F x ^^ present (x, entries L)) = remaining F L x := by
  by_cases hx : x ∈ L
  · have hf := (mem_filter.mp (hL hx)).2
    simp [remaining, hx, hf, (membership _ _).mpr hx]
  · have he := Bool.eq_false_iff.mpr (mt (membership x L).mp hx)
    simp [remaining, hx, he]

omit [DecidableEq X] [Nonempty X] in
/-- Exact dimension of the allocated memory. Each n-bit address costs n
qubits in the explicit uncompressed representation. -/
theorem size {n : ℕ} (hN : Fintype.card X = 2^n) (r : ℕ) :
    Nonempty (Store X r ≃ Reg (n*r)) := by
  apply Fintype.card_eq.mp
  rw [card_reg, Fintype.card_fun, Fintype.card_fin, hN, pow_mul]

end Qatlib.Papers.QCounting98.MainResults.Strike
