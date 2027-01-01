/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinarySemantics

@[expose] public section

/-!
# Translating the direct polynomial compiler into ordinary calls

The unexpanded logical word depends on the signal frame, the coefficient
mass, the pulse time and the chosen factorization. The emitted gates use
only this word and the known reference branch.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.RepeatedLind23.MainResults.Direct

/-- The ordinary preparation acts only on the physical label. At zero mass
the emitted word is empty, so we specify the identity for completeness. -/
def prepare (I : Type) [DecidableEq I] (z : J) (c : J → ℂ) :=
  prepareRegister (I := I) (if coefficientMass c = 0 then 1 else coefficientPrepare c z)

/-- Unitarity of the ordinary preparation at every mass. -/
theorem prepare_unitary (z : J) (c : J → ℂ) : prepare I z c ∈ Matrix.unitaryGroup _ ℂ := by
  apply prepareRegister_unitary
  split
  · exact one_mem _
  · exact coefficientPrepare_unitary _ _ (lt_of_le_of_ne (coefficientMass_nonneg _) (Ne.symm ‹_›))

/-- A direct word before insertion of the preparation instructions. -/
def Source (z : J) (c : J → ℂ) (τ : ℝ) (n : ℕ)
    (v : List (AdjointStep (Host (J × I)))) : Prop :=
  if coefficientMass c = 0 then v = [] else
    ∃ q, ∃ s : Sequence (2*n) (Direct.phase (coefficientMass c * τ) n) q,
      v = word (prepareLift (I := I) (Ket z)) n s

/-- Every direct pulse is an expansion of a well-formed source word, including
the zero-mass case. -/
theorem source_word {z : J} {c : J → ℂ} {τ : ℝ} {n : ℕ}
    {w : List (AdjointStep (Host (J × I)))} (h : Produced z c τ n w) :
    ∃ v, Source z c τ n v ∧ WellFormedAdjointCircuit v ∧ w = expand (prepare I z c) v := by
  by_cases hz : coefficientMass c = 0
  · rw [Produced,ite_eq_left hz] at h
    exact ⟨[],by simp [Source,hz],by simp,by rw [h,expand]⟩
  · rw [Produced,ite_eq_right hz] at h
    obtain ⟨q,s,rfl⟩ := h
    have hi : IsIsometry (prepareLift (I := I) (Ket z)) :=
      prepareLift_isIsometry _ (by simp [Qatlib.Foundations.PureStateMath.Ket])
    refine ⟨_,?_,word_legal hi s,?_⟩
    · rw [Source,ite_eq_right hz]
      exact ⟨q,s,rfl⟩
    · rw [prepare,ite_eq_right hz]

/-- Exact costs and logical action of an ordinary instruction word, tied to
the source rotations by the emitted syntax. -/
def Implements (z : J) (c : J → ℂ) (U : J → Matrix I I ℂ) (K : Matrix I I ℂ)
    (τ : ℝ) (n : ℕ) (w : List (AdjointStep (Host (J × I)))) (b : List (Letter J I)) : Prop :=
  let V := execute (prepare I z c) (select (phaseAbsorbed c U)) b
  (∃ v, Source z c τ n v ∧ b = emit K v ∧ w = expand (prepare I z c) v) ∧
    Legal b ∧ V ∈ Matrix.unitaryGroup _ ℂ ∧
    V * blank z (Host (J × I)) = blank z (Host (J × I)) * evaluate (query c U) w ∧
    costs b = (2 * adjointQueryCount w,adjointQueryCount w,adjointGateCount w + adjointQueryCount w) ∧
    2 * adjointQueryCount w ≤ adjointGateCount w

/-- Replace controlled accesses by ordinary calls and recover every original
logical column exactly. The two oracle counts are bounded by the former
combined charge. -/
theorem transfer {z : J} {c : J → ℂ} {τ : ℝ} {n : ℕ}
    {w : List (AdjointStep (Host (J × I)))} (h : Produced z c τ n w)
    (U : J → Matrix I I ℂ) (hu : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    {K : Matrix I I ℂ} (hk : phaseAbsorbed c U z = K) :
    ∃ b, Implements z c U K τ n w b := by
  obtain ⟨v,hv,hw,rfl⟩ := source_word h
  have hs := phaseAbsorbed_unitary c U hu
  have hr : K ∈ Matrix.unitaryGroup _ ℂ := hk ▸ hs z
  have hp := prepare_unitary (I := I) z c
  have hl := emit_legal hr hw
  have hq := expand_counts (prepare I z c) v
  refine ⟨emit K v,⟨v,hv,rfl,rfl⟩,hl,execute_unitary hp (select_unitary _ hs) hl,?_,?_,?_⟩
  · rw [query,expand_eval]
    exact emit_action hp _ z hr hk v
  · rw [emit_costs,hq.1,hq.2]
    congr 2
    omega
  · rw [hq.1,hq.2]
    omega

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
