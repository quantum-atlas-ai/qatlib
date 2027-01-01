/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Plan

@[expose] public section

/-!
# A single schedule for counted matrix decomposition and execution

Given a sequence of known local unitaries, compile the computed
two-level programs on their actual sites. Every prefix bound refers
to the same list of native instructions. The classical count here
ends with the two-level coefficients. The quantum gate count includes
the single-qubit gates and CNOTs of a native realization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates LocalSupport Synthesis
open Sequence

variable {N L q : ℕ} {T : ℕ → Finset (Fin N)}
    {U : ℕ → Matrix (Reg N) (Reg N) ℂ}

/-- Exact arithmetic cost of computing the two-level instructions of
the first `L` local matrices, including phase corrections. -/
def totalWork (T : ℕ → Finset (Fin N)) (U : ℕ → Matrix (Reg N) (Reg N) ℂ) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, (plan (T j) (U j)).work

theorem total_bound (h : ∀ j < L, LocalUnitary (splitSites (T j)) (U j))
    (hs : ∀ j < L, (T j).card ≤ q) : totalWork T U L ≤ L * (15 * 8^q) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range L, 15 * 8^q := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h' := Finset.mem_range.mp hj
      exact (plan_spec (h j h')).2.2.2.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (hs j h')))
    _ = _ := by simp

/-- Each placed list implements the computed word and the requested
operator on all inputs, including inputs entangled with other sites.
The count at any prefix uses that same list, with no oracle queries. -/
theorem compile_sequence (i : Fin N) (h : ∀ j < L, LocalUnitary (splitSites (T j)) (U j))
    (hs : ∀ j < L, (T j).card ≤ q) :
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ j < L, let r := plan (T j) (U j)
        Implements (U j) (gs j) ∧ Inside (EmptySupport.physical i (T j)) (gs j) ∧
        (gs j).length ≤ gateBudget (T j).card ∧
        Implements (lift (layout (T j)) (twoLevelProgram r.value)) (gs j) ∧
        (∀ g ∈ r.value, twoLevelLegal g) ∧ r.work ≤ 15 * 8^(T j).card ∧
        ((T j).Nonempty → (gs j).length ≤ 768 * ((T j).card+1)^3 * r.value.length) ∧
        (T j = ∅ → (gs j).length = 1 ∧ cnots (gs j) = 0)) ∧
      ∀ k ≤ L, let w := schedule gs k
        reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        GateCount (reflectionCompile w) = (∑ j ∈ Finset.range k, (gs j).length) ∧
        GateCount (reflectionCompile w) ≤ k * gateBudget q ∧ cnots w ≤ k * gateBudget q ∧
        totalWork T U k ≤ k * (15 * 8^q) ∧
        ∀ ψ : State (Reg N), output w ψ = qiteSeq U ψ k := by
  have hex (j : ℕ) : ∃ w : List (ReflectionGate N), j < L →
      let ts := (plan (T j) (U j)).value
      Implements (lift (layout (T j)) (twoLevelProgram ts)) w ∧ Implements (U j) w ∧
      Inside (EmptySupport.physical i (T j)) w ∧ w.length ≤ gateBudget (T j).card ∧
      ((T j).Nonempty → w.length ≤ 768 * ((T j).card+1)^3 * ts.length) ∧
      (T j = ∅ → w.length = 1 ∧ cnots w = 0) := by
    by_cases hj : j < L
    · obtain ⟨w, hw⟩ := realize i (h j hj)
      exact ⟨w, fun _ => hw⟩
    exact ⟨[], fun h => (hj h).elim⟩
  choose gs hg using hex
  refine ⟨gs, ?_, ?_⟩
  · intro j hj
    obtain ⟨hr, hu, hi, hb, hp, he⟩ := hg j hj
    have hspec := plan_spec (h j hj)
    exact ⟨hu, hi, hb, hr, hspec.1, hspec.2.2.2, hp, he⟩
  · intro k hk w
    have ha (j : ℕ) (hj : j < k) := (hg j (hj.trans_le hk)).2.1
    have hc (j : ℕ) (hj : j < k) := hs j (hj.trans_le hk)
    obtain ⟨h₁,h₂,h₃⟩ := counts (S := T) (gs := gs) (k := k) (q := q) hc
      (fun j hj => (hg j (hj.trans_le hk)).2.2.2.1)
    exact ⟨legal ha, queryCount_reflectionCompile _, total_count gs k, h₁.trans h₂,
      h₃, total_bound (fun j hj => h j (hj.trans_le hk)) hc, output_eq ha⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
