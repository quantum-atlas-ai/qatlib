/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact terminal search with no redundant confirmation

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Unknown
variable {p : Fin n → ℝ}

open Qatlib.Concepts.AmplitudeCore.CountedPower

variable (e : Layout n d)

private theorem forced {φ : QState (Fin d)} (hφ : Normalized φ) {i : Fin d}
    (hi : MeasureProb φ {i} = 1) (j : Fin d) (hj : j ≠ i) : BornProb φ j = 0 := by
  have hu : ∑ a, BornProb φ a = 1 := measureProb_univ hφ
  rw [MeasureProb,sum_singleton] at hi
  have hle := single_le_sum (s := univ.erase i) (f := BornProb φ)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hj,mem_univ j⟩)
  rw [sum_erase_eq_sub (mem_univ i),hu,hi,sub_self] at hle
  exact le_antisymm hle (sq_nonneg _)

/-- Read out the address directly. No confirmation is needed with
the unique-mark promise and a state of unit marked mass. -/
def report (z : Fin d) :=
  inspect (e z).1.1 (fun _ => z) (fun i => answer (e i).1.1)

theorem reported {φ : QState (Fin d)} (hφ : Normalized φ) (z : Fin d)
    (x : Fin n) (hi : MeasureProb φ {slot e x} = 1) (u v : ℝ) :
    play (query e x) (report e z) z φ x u v = u := by
  rw [report,inspect_value (query_unitary e x),sum_eq_single_of_mem (slot e x) (mem_univ _)]
  · rw [MeasureProb,sum_singleton] at hi
    rw [hi,one_mul,slot,e.apply_symm_apply]
    change reward _ (.halt false) (fun _ _ => x) _ _ _ _ = _
    rw [final_value,column_mass,measureProb_univ (normalized_ket _)]
    simp
  · intro j _ hj
    rw [forced hφ hi j hj,zero_mul]

/-- The terminal search uses no advice and has exactly the rounded
membership count of the source's Theorem 1.1. -/
def direct (z : Fin d) :=
  prepend (preparedAACircuit (loader e univ z).choose z (rotations n))
    (prepared_aa_actual_circuit _ z ∅ _ (loader e univ z).choose_spec.1).1 (report e z)

theorem direct_value (z : Fin d) (x : Fin n) (u v : ℝ) :
    play (query e x) (direct e z) z (Ket z) x u v = u + v * (rotations n:ℝ) := by
  let A := (loader e univ z).choose
  have ha : A ∈ unitaryGroup (Fin d) ℂ := (loader e univ z).choose_spec.1
  obtain ⟨hc,hq,_,_⟩ := prepared_aa_actual_circuit A z {slot e x} (rotations n) ha
  have hn := normalized_run _ (query_unitary e x) _ hc (normalized_ket z)
  have he : MeasureProb (Run (query e x) (preparedAACircuit A z (rotations n)) (Ket z))
      {slot e x} = 1 := by
    have ha' := block_chance e univ z x
    rw [card_univ,Fintype.card_fin,ite_eq_left (mem_univ x)] at ha'
    rw [marked]
    exact (born_probability ha z {slot e x} (rotations n)).trans ha'
  rw [direct,proceeded (query_unitary e x) _ _ _ _ (normalized_ket z),
    reported e hn z x he,hq]
  ring

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
