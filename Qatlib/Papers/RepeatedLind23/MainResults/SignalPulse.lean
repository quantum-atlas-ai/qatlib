/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalEncoding
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalWord

@[expose] public section

/-!
# Controlled PREPARE and SELECT for a collision

The zero-mass case is an identity pulse. This branch uses no oracle calls
and does not require preparing a normalized all-zero list.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Controlled SELECT of the phase-adjusted branches. -/
def query (c : J → ℂ) (U : J → Matrix I I ℂ) :=
  oracle (select (phaseAbsorbed c U))

/-- Workspace embedding of a physical input. -/
def initial (z : J) : Matrix (Host (J × I)) I ℂ := frame (prepareLift (I := I) (Ket z))

theorem initial_isometry (z : J) : IsIsometry (initial (I := I) z) := by
  apply scaleEightFrame_isometry
  apply averageFrame_isIsometry
  apply averageFrame_isIsometry
  exact prepareLift_isIsometry _ (by simp [Qatlib.Foundations.PureStateMath.Ket])

/-- SELECT charge for one pulse. The preparation charge is twice this. -/
def queries (α τ η : ℝ) := if α = 0 then 0 else calls (α * τ) η

/-- Charge for all fixed gates including controlled PREPARE and its inverse. -/
def gates (α τ η : ℝ) :=
  if α = 0 then 0 else 27 * (4 * degree (α * τ) η + 6) + 79 + 2 * calls (α * τ) η

/-- Expanded instruction word with both counts and a clean-workspace estimate. -/
theorem synthesize (z : J) (c : J → ℂ) (U : J → Matrix I I ℂ)
    (hu : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (A : Matrix I I ℂ) (ha : A.IsHermitian) (heq : (∑ j, c j • U j) = A)
    (τ : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ w : List (AdjointStep (Host (J × I))), WellFormedAdjointCircuit w ∧
      adjointQueryCount w = queries (coefficientMass c) τ η ∧
      adjointGateCount w = gates (coefficientMass c) τ η ∧
      evaluate (query c U) w ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖evaluate (query c U) w * initial (I := I) z - initial (I := I) z * HamiltonianEvolution A τ‖ ≤ η := by
  rcases (coefficientMass_nonneg c).eq_or_lt with hz | hp
  · have hA : A = 0 := by
      rw [← heq]
      simp [(coefficientMass_eq_zero_iff c).mp hz.symm]
    exact ⟨[],by simp,by simp [adjointQueryCount, queries, ← hz],
      by simp [adjointGateCount, gates, ← hz],one_mem _,
      by simp [evaluate, hA, HamiltonianEvolution, Matrix.one_mul, Matrix.mul_one, he.le]⟩
  have hec := coefficientLCUUnitary_projectedEncoding c U z hp hu
  have he' : (∑ j, (c j / (coefficientMass c : ℂ)) • U j) =
      (coefficientMass c : ℂ)⁻¹ • A := by
    rw [← heq, Finset.smul_sum]
    simp only [smul_smul, mul_comm (coefficientMass _ : ℂ)⁻¹, ← div_eq_mul_inv]
  rw [he'] at hec
  obtain ⟨w,hw,hq,hg,hW,hb⟩ :=
    compile (ha.smul (by simp [IsSelfAdjoint])) hec (coefficientMass c * τ) he
  let P := prepareRegister (I := I) (coefficientPrepare c z)
  have hc := expand_counts P w
  refine ⟨expand P w, expand_unitary (prepareRegister_unitary
    (coefficientPrepare_unitary c z hp)) hw, ?_, ?_, ?_, ?_⟩
  · rw [hc.1, hq, queries, ite_eq_right hp.ne']
  · rw [hc.2, hq, hg, gates, ite_eq_right hp.ne']
  · rw [query, expand_eval]
    exact hW
  · have ha' : (coefficientMass c : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have ht : HamiltonianEvolution ((coefficientMass c : ℂ)⁻¹ • A)
        (coefficientMass c * τ) = HamiltonianEvolution A τ := by
      unfold HamiltonianEvolution
      rw [smul_smul, Complex.ofReal_mul]
      congr 2
      field_simp
    rw [ht] at hb
    rw [query, expand_eval]
    exact hb

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
