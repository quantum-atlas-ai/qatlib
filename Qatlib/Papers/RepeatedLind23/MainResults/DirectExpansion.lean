/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectPulse
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalPulse

@[expose] public section

/-!
# The unamplified collision with explicit controlled PREPARE and SELECT

The positive-mass word is exactly a polynomial rotation sequence and
compensating shift expanded into controlled LCU primitives. A zero-mass
list needs no normalization or oracle calls.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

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
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Number of controlled SELECT or adjoint SELECT calls. -/
def selects (α : ℝ) (n : ℕ) := if α = 0 then 0 else 6*n

/-- Number of matrix gates, including two preparations per SELECT call. -/
def fixed (α : ℝ) (n : ℕ) := if α = 0 then 0 else 22*n + 1

/-- Checkable syntactic form of the direct pulse, including its empty branch. -/
def Produced (z : J) (c : J → ℂ) (τ : ℝ) (n : ℕ)
    (w : List (AdjointStep (Host (J × I)))) : Prop :=
  if coefficientMass c = 0 then w = [] else
    ∃ q, ∃ s : Sequence (2*n) (phase (coefficientMass c * τ) n) q,
      w = expand (prepareRegister (I := I) (coefficientPrepare c z))
        (word (prepareLift (I := I) (Ket z)) n s)

/-- Synthesis with exact charged costs and an operator norm bound before
any auxiliary space is traced out. -/
theorem pulse (z : J) (c : J → ℂ) (U : J → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (A : Matrix I I ℂ) (ha : A.IsHermitian) (heq : (∑ j, c j • U j) = A)
    (τ : ℝ) {η : ℝ} {n : ℕ} (he : 0 < η) (hd : Sufficient (coefficientMass c * τ) η n) :
    ∃ w : List (AdjointStep (Host (J × I))), Produced z c τ n w ∧ WellFormedAdjointCircuit w ∧
      adjointQueryCount w = selects (coefficientMass c) n ∧
      adjointGateCount w = fixed (coefficientMass c) n ∧
      evaluate (query c U) w ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖evaluate (query c U) w * initial (I := I) z - initial (I := I) z * HamiltonianEvolution A τ‖ ≤ η := by
  rcases (coefficientMass_nonneg c).eq_or_lt with hz | hp
  · have hA : A = 0 := by
      rw [← heq]
      simp [(coefficientMass_eq_zero_iff c).mp hz.symm]
    exact ⟨[],by simp [Produced,← hz],by simp,by simp [adjointQueryCount,selects,← hz],
      by simp [adjointGateCount,fixed,← hz],one_mem _,
      by simp [evaluate,hA,HamiltonianEvolution,Matrix.one_mul,Matrix.mul_one,he.le]⟩
  have hec := coefficientLCUUnitary_projectedEncoding c U z hp hu
  have he' : (∑ j, (c j / (coefficientMass c : ℂ)) • U j) =
      (coefficientMass c : ℂ)⁻¹ • A := by
    rw [← heq,Finset.smul_sum]
    simp only [smul_smul,mul_comm (coefficientMass _ : ℂ)⁻¹,← div_eq_mul_inv]
  rw [he'] at hec
  obtain ⟨q,⟨s⟩⟩ := sequence_exists hd
  obtain ⟨hw,hb⟩ := word_accuracy (ha.smul (by simp [IsSelfAdjoint])) hec he hd s
  let F := prepareLift (I := I) (Ket z)
  let P := prepareRegister (I := I) (coefficientPrepare c z)
  have hc := expand_counts P (word F n s)
  refine ⟨expand P (word F n s),?_,expand_unitary (prepareRegister_unitary
    (coefficientPrepare_unitary c z hp)) (word_legal hec.left_isometry s),?_,?_,?_,?_⟩
  · rw [Produced,ite_eq_right hp.ne']
    exact ⟨q,s,rfl⟩
  · rw [hc.1,(word_counts F s).1,selects,ite_eq_right hp.ne']
  · rw [hc.2,(word_counts F s).2,(word_counts F s).1,fixed,ite_eq_right hp.ne']
    omega
  · rw [query,expand_eval]
    exact hw
  · have ha' : (coefficientMass c : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have ht : HamiltonianEvolution ((coefficientMass c : ℂ)⁻¹ • A)
        (coefficientMass c * τ) = HamiltonianEvolution A τ := by
      unfold HamiltonianEvolution
      rw [smul_smul,Complex.ofReal_mul]
      congr 2
      field_simp
    rw [ht] at hb
    rw [query,expand_eval]
    exact hb

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
