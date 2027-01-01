/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

/-!
# Composing actual QITE gate lists on changing supports

The k-th prefix executes the first k local updates in chronological
order on the same N physical qubits. Its size is the sum of the
actual list lengths. The support may differ at every update.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}
open Synthesis EmptySupport

variable {U : ℕ → Matrix (Reg N) (Reg N) ℂ}
variable {S : ℕ → Finset (Fin N)} {gs : ℕ → List (ReflectionGate N)}
variable {k L q : ℕ}

/-- Concatenate the first k compiled updates, starting at index zero. -/
def schedule (gs : ℕ → List (ReflectionGate N)) (k : ℕ) : List (ReflectionGate N) :=
  (List.range k).flatMap gs

/-- Each new update is run after the entire previous prefix. -/
theorem schedule_succ (gs : ℕ → List (ReflectionGate N)) (k : ℕ) :
    schedule gs (k+1) = schedule gs k ++ gs k := by
  simp [schedule,List.range_succ]

/-- Exact gate count of the same concatenated program. -/
theorem total_count (gs : ℕ → List (ReflectionGate N)) (k : ℕ) :
    GateCount (reflectionCompile (schedule gs k)) = ∑ j ∈ Finset.range k, (gs j).length := by
  rw [gateCount_reflectionCompile]
  induction k with
  | zero => simp [schedule]
  | succ k ih => rw [schedule_succ,List.length_append,ih,Finset.sum_range_succ]

/-- All instructions remain legal on every executed prefix. -/
theorem legal {k : ℕ} (h : ∀ j < k, Implements (U j) (gs j)) :
    reflectionLegal (schedule gs k) := by
  intro g hg
  obtain ⟨j,hj,hg⟩ := List.mem_flatMap.mp hg
  exact (h j (List.mem_range.mp hj)).1 g hg

/-- The entire prefix acts as the original QITE recurrence on any input.
In particular, each update is applied to the output of the preceding updates. -/
theorem run (h : ∀ j < k, Implements (U j) (gs j)) (ψ : State (Reg N)) :
    Run 1 (reflectionCompile (schedule gs k)) ψ = ⇑(qiteSeq U ψ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [schedule_succ,reflectionCompile_append,run_append,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),qiteSeq]
    exact (h k (Nat.lt_succ_self _)).run _

/-- Read out the pure state of a concrete program in QITE coordinates. -/
def output (w : List (ReflectionGate N)) (ψ : State (Reg N)) : State (Reg N) :=
  (EuclideanSpace.equiv (Reg N) ℂ).symm (Run 1 (reflectionCompile w) ψ)

/-- The actual output in the original state type, with no extraction
of ancillary registers. -/
theorem output_eq (h : ∀ j < k, Implements (U j) (gs j)) (ψ : State (Reg N)) :
    output (schedule gs k) ψ = qiteSeq U ψ k := by
  rw [output,run h]
  rfl

/-- If the supports vary, the native total is bounded by the sum of the
corresponding local bounds and hence by a uniform per-update budget. -/
theorem counts (hs : ∀ j < k, (S j).card ≤ q)
    (hb : ∀ j < k, (gs j).length ≤ gateBudget (S j).card) :
    let w := schedule gs k
    GateCount (reflectionCompile w) ≤ (∑ j ∈ Finset.range k, gateBudget (S j).card) ∧
    (∑ j ∈ Finset.range k, gateBudget (S j).card) ≤ k * gateBudget q ∧
    cnots w ≤ k * gateBudget q := by
  intro w
  have h₁ : GateCount (reflectionCompile w) ≤ ∑ j ∈ Finset.range k, gateBudget (S j).card := by
    rw [total_count]
    exact Finset.sum_le_sum fun j hj => hb j (Finset.mem_range.mp hj)
  have h₂ : (∑ j ∈ Finset.range k, gateBudget (S j).card) ≤ k * gateBudget q := by
    calc
      _ ≤ ∑ _ ∈ Finset.range k, gateBudget q :=
        Finset.sum_le_sum fun j hj => gateBudget_mono (hs j (Finset.mem_range.mp hj))
      _ = _ := by simp
  exact ⟨h₁,h₂,(cnots_le w).trans (h₁.trans h₂)⟩

/-- On a nonempty register one choice of local programs certifies every
prefix, with exact counts and action on all inputs. When the support is
empty the named existing wire carries the scalar phase. -/
theorem compile_sequence (i : Fin N) (h : ∀ j < L, LocalUnitary (splitSites (S j)) (U j))
    (hs : ∀ j < L, (S j).card ≤ q) :
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ j < L, Implements (U j) (gs j) ∧ Inside (physical i (S j)) (gs j) ∧
        (gs j).length ≤ gateBudget (S j).card ∧ (S j = ∅ → (gs j).length = 1 ∧ cnots (gs j) = 0)) ∧
      ∀ k ≤ L, let w := schedule gs k
        reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        GateCount (reflectionCompile w) = (∑ j ∈ Finset.range k, (gs j).length) ∧
        GateCount (reflectionCompile w) ≤ k * gateBudget q ∧ cnots w ≤ k * gateBudget q ∧
        ∀ ψ : State (Reg N), output w ψ = qiteSeq U ψ k := by
  have hex (j : ℕ) : ∃ w : List (ReflectionGate N), j < L →
      Implements (U j) w ∧ Inside (physical i (S j)) w ∧ w.length ≤ gateBudget (S j).card ∧
      (S j = ∅ → w.length = 1 ∧ cnots w = 0) := by
    by_cases hj : j < L
    · obtain ⟨w,hw⟩ := EmptySupport.compile i (h j hj)
      exact ⟨w,fun _ => hw⟩
    exact ⟨[],fun he => (hj he).elim⟩
  choose gs hg using hex
  refine ⟨gs,hg,?_⟩
  intro k hk w
  have ha (j : ℕ) (hj : j < k) := (hg j (hj.trans_le hk)).1
  obtain ⟨h₁,h₂,h₃⟩ := counts (S := S) (gs := gs) (k := k) (q := q)
    (fun j hj => hs j (hj.trans_le hk)) (fun j hj => (hg j (hj.trans_le hk)).2.2.1)
  exact ⟨legal ha,queryCount_reflectionCompile _,total_count gs k,h₁.trans h₂,h₃,output_eq ha⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
