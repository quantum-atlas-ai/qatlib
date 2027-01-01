/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Total

@[expose] public section

/-!
# Full gate selection and execution for a sequence of local matrices

Given the unitary entries, `compile_native_sequence` covers every
prefix of the actual gate lists computed by `nativeSteps`. The
classical count includes both numerical elimination and native gate
parameters. The exact sequence equality concerns all input states.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates LocalSupport Synthesis

open Sequence

variable {N L q : ℕ} {T : ℕ → Finset (Fin N)}
    {U : ℕ → Matrix (Reg N) (Reg N) ℂ}

/-- Addressing a compact program on physical sites does not change the
number of CNOTs. -/
theorem cnots_place (S : Finset (Fin N)) (gs : List (ReflectionGate S.card)) :
    cnots (gs.map (place S)) = cnots gs := by
  unfold cnots
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨i,A⟩ | ⟨i,j⟩ <;> simp [place,List.filter_cons,ih]

/-- Count the CNOTs of the executed lists, including the empty prefix. -/
theorem cnots_schedule (gs : ℕ → List (ReflectionGate N)) (k : ℕ) :
    cnots (schedule gs k) = ∑ j ∈ Finset.range k, cnots (gs j) := by
  induction k with
  | zero => simp [schedule,cnots]
  | succ k ih =>
    rw [schedule_succ,Finset.sum_range_succ,← ih]
    simp [cnots]

/-- The native compiler realizes each prescribed local matrix via
its computed two-level word. Prefixes have exact gate and CNOT
counts, zero queries and separate bounds on real arithmetic and
execution. The final action retains all global phases.
The costs start with the unitary entries and a fixed layout, and
exclude bit precision and matrix exponential evaluation. -/
theorem compile_native_sequence (i : Fin N)
    (h : ∀ j < L, LocalUnitary (splitSites (T j)) (U j))
    (hs : ∀ j < L, (T j).card ≤ q) :
    let gs := nativeSteps i T U
    (∀ j < L, Implements (U j) (gs j) ∧ Inside (EmptySupport.physical i (T j)) (gs j) ∧
      Implements (lift (layout (T j)) (twoLevelProgram (plan (T j) (U j)).value)) (gs j) ∧
      (T j = ∅ → (gs j).length = 1 ∧ cnots (gs j) = 0)) ∧
    ∀ k ≤ L, let w := schedule gs k
      reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) = (∑ j ∈ Finset.range k, (gs j).length) ∧
      cnots w = (∑ j ∈ Finset.range k, cnots (gs j)) ∧
      GateCount (reflectionCompile w) ≤ k * gateBound q ∧ cnots w ≤ k * gateBound q ∧
      nativeTotalWork i T U k ≤ k * workBound q ∧
      nativeTotalWork i T U k + GateCount (reflectionCompile w) ≤ k * (21 * 64^q) ∧
      ∀ ψ : State (Reg N), output w ψ = qiteSeq U ψ k := by
  intro gs
  constructor
  · intro j hj
    obtain ⟨hu,hi,-,-,he,-,-,-,hz⟩ := compileSites_spec i (h j hj)
    exact ⟨hu,hi,he,hz⟩
  · intro k hk w
    have hu (j : ℕ) (hj : j < k) : Implements (U j) (gs j) :=
      (compileSites_spec i (h j (hj.trans_le hk))).1
    obtain ⟨hg,hw,hb⟩ := native_bound (L := k) (T := T) (q := q) i
      (fun j hj => h j (hj.trans_le hk)) (fun j hj => hs j (hj.trans_le hk))
    exact ⟨legal hu,queryCount_reflectionCompile w,total_count gs k,cnots_schedule gs k,
      hg,(cnots_le w).trans hg,hw,hb,output_eq hu⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
