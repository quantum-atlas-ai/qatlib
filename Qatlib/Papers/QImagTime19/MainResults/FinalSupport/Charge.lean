/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Schedule
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence

@[expose] public section

/-!
# Charge the large terminal block exactly once

For the local output target of arXiv:1901.07653v3, Equation (38),
the ordinary slots use only the physical sites of the original
terms. Only the final slot can require the larger block. The bound
counts execution of a known sequence. It includes neither the cost
of finding the matrices nor any readout or statistical costs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

variable {N m L k q : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}
    {B : Finset (Fin N)} {U : ℕ → Matrix (Bits N) (Bits N) ℂ}

/-- Sum the charges of the actual supports, distinguishing the final
slot from the ordinary slots even for a single term. -/
theorem slot_sum (hL : 0 < L) (hk : ∀ j, (S j).card ≤ k) (hB : B.card ≤ q) :
    ∑ t ∈ Finset.range L, gateBudget (slot S B L t).card ≤
      (L - 1) * gateBudget (min N k) + gateBudget (min N (q+k)) := by
  cases L with
  | zero => omega
  | succ l =>
    rw [Finset.sum_range_succ,Nat.succ_sub_one]
    refine add_le_add ?_ (gateBudget_mono (le_min ?_ ?_))
    · calc
        _ ≤ ∑ _t ∈ Finset.range l, gateBudget (min N k) := by
          refine Finset.sum_le_sum fun t ht => gateBudget_mono ?_
          have h := Finset.mem_range.mp ht
          rw [slot,ite_eq_right (by omega : t+1 ≠ l+1)]
          exact le_min (by simpa using Finset.card_le_univ (S (index m t))) (hk _)
        _ = _ := by simp
    · simpa using Finset.card_le_univ (slot S B (l+1) l)
    · rw [slot,ite_eq_left rfl]
      exact (Finset.card_union_le _ _).trans (by have := hk (index m l); omega)

/-- A legal gate list on the original qubits, with exact action,
zero oracle queries and one exceptional contribution to both gate
counts. An empty support uses the given physical wire for a phase. -/
theorem compile_ordered (i : Fin N) (hL : 0 < L) (hk : ∀ j, (S j).card ≤ k) (hB : B.card ≤ q)
    (hl : ∀ t, LocalUnitary (splitSites (slot S B L t)) (U t)) :
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ j < L, Implements (U j) (gs j) ∧ Inside (physical i (slot S B L j)) (gs j) ∧
        (gs j).length ≤ gateBudget (slot S B L j).card ∧
        (slot S B L j = ∅ → (gs j).length = 1 ∧ cnots (gs j) = 0)) ∧
      let w := Sequence.schedule gs L
      reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) = (∑ j ∈ Finset.range L, (gs j).length) ∧
      GateCount (reflectionCompile w) ≤
        (L - 1) * gateBudget (min N k) + gateBudget (min N (q+k)) ∧
      cnots w ≤ (L - 1) * gateBudget (min N k) + gateBudget (min N (q+k)) ∧
      ∀ ψ : State (Bits N), Sequence.output w ψ = qiteSeq U ψ L := by
  obtain ⟨gs,hg,hw⟩ := Sequence.compile_sequence (L := L) (q := N) (S := slot S B L) i
    (fun j _ => hl j) (fun j _ => by simpa using Finset.card_le_univ (slot S B L j))
  obtain ⟨h₁,h₂,h₃,_,_,he⟩ := hw L le_rfl
  have hb : GateCount (reflectionCompile (Sequence.schedule gs L)) ≤
      (L - 1) * gateBudget (min N k) + gateBudget (min N (q+k)) := by
    rw [h₃]
    exact (Finset.sum_le_sum fun j hj =>
      (hg j (Finset.mem_range.mp hj)).2.2.1).trans (slot_sum hL hk hB)
  exact ⟨gs,hg,h₁,h₂,h₃,hb,(cnots_le _).trans hb,he⟩

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
