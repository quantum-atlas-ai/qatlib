/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ClockWord
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.PairPayoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stopping at the first marked draw

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace ClassicalPick
variable {I : Type} [DecidableEq I]

/-- Test the first candidate and stop on a marked label. The last
candidate is returned for free, including in the zero-query case.
The second component records the number of membership queries made. -/
def sample (U : Finset I) : (q : ℕ) → (Fin (q+1) → I) → I × ℕ
  | 0, a => (a 0, 0)
  | q+1, a =>
    if a 0 ∈ U then
      let b := sample U q (fun i => a i.succ)
      (b.1, b.2 + 1)
    else (a 0, 1)

/-- A failure means every draw missed, and in this case every allowed
query was used. Earlier termination never exceeds the budget. -/
theorem run (U : Finset I) (q : ℕ) (a : Fin (q+1) → I) :
    (sample U q a).2 ≤ q ∧
    ((sample U q a).1 ∈ U ↔ ∀ j, a j ∈ U) ∧
    ((sample U q a).1 ∈ U → (sample U q a).2 = q) := by
  induction q with
  | zero => simp [sample, Fin.forall_fin_one]
  | succ q ih =>
    obtain ⟨hb,hm,hq⟩ := ih (fun i => a i.succ)
    by_cases h : a 0 ∈ U
    · rw [sample,ite_eq_left h]
      exact ⟨Nat.succ_le_succ hb,hm.trans
        ⟨fun t j => Fin.cases h t j,fun t j => t j.succ⟩,
        fun ht => congrArg Nat.succ (hq ht)⟩
    · rw [sample,ite_eq_right h]
      refine ⟨by dsimp;omega,⟨fun t => False.elim (h t),fun t => t 0⟩,?_⟩
      exact fun t => False.elim (h t)

variable [Fintype I]

private def failedTrajectories (U : Finset I) (q : ℕ) :
    {a : Fin (q+1) → I // (sample U q a).1 ∈ U} ≃ (Fin (q+1) → ↥U) where
  toFun a j := ⟨a.val j, ((run U q a.val).2.1.mp a.property) j⟩
  invFun b := ⟨fun j => (b j).val, (run U q _).2.1.mpr fun j => (b j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform draws with replacement, including the final untested
guess. The failure event for the actual stopping rule is counted. -/
def sampleRisk (U : Finset I) (q : ℕ) : ℝ :=
  (Fintype.card {a : Fin (q+1) → I // (sample U q a).1 ∈ U} : ℝ) /
    Fintype.card (Fin (q+1) → I)

/-- The classical term of the query comparison in Section 4. -/
theorem sampleRisk_eq (U : Finset I) (q : ℕ) :
    sampleRisk U q = ((U.card:ℝ)/Fintype.card I)^(q+1) := by
  rw [sampleRisk, Fintype.card_congr (failedTrajectories U q)]
  simp [div_pow]

/-- One test and a free guess recovers the independent two-pick baseline. -/
theorem first_budget (U : Finset I) : sampleRisk U 1 = independent U := by
  rw [sampleRisk_eq,independent_eq,classicalTwoPickFailure,sub_sub_cancel]

/-- Compare the physical readout (including the reusable six-state
register) with the uniform stopping algorithm at exactly its budget
of forward and inverse target calls. -/
theorem same_budget (n : ℕ) (S : Finset (Reg n)) (m : ℕ) :
    let s := ZeroStr n
    let w := (fixedPointTargetWord s m).map extendStep
    let v := evaluatePrepared (sixOracle S) (beside (HadamardN n)) w *ᵥ loaded (Ket s)
    1-(∑ x ∈ S, ∑ b, BornProb v (x,b)) ≤ sampleRisk Sᶜ (preparedDataQueries w) := by
  dsimp only
  have h := clock_probability n S m
  dsimp only at h
  rw [h, sub_sub_cancel,sampleRisk_eq, Finset.card_compl,
    Nat.cast_sub (Finset.card_le_univ S),sub_div]
  have hp : (0:ℝ) < Fintype.card (Reg n) := by positivity
  rw [div_self hp.ne']
  apply quantum_failure_le_classical_query
  · exact sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast Finset.card_le_univ S))
  · exact sub_le_self _ (by positivity)

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
