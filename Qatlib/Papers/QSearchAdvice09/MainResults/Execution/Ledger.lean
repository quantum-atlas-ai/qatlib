/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Oracle
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directional oracle counts for the verified amplification word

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

/-- Count the two orientations separately in the executable preparation word. -/
def direction (forward : Bool) : List (PreparedStep (Fin d)) → ℕ
  | [] => 0
  | .prepareForward :: cs => direction forward cs + if forward then 1 else 0
  | .prepareBackward :: cs => direction forward cs + if forward then 0 else 1
  | _ :: cs => direction forward cs

theorem split_access (z : Fin d) (k : ℕ) :
    direction true (preparedAAWord z k) = k+1 ∧
    direction false (preparedAAWord z k) = k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    unfold preparedAAWord at *
    simp only [List.replicate_succ,List.flatten_cons,
      List.cons_append,List.nil_append,direction,ite_true,Bool.false_eq_true,ite_false,
      Nat.add_zero,ih.1,ih.2]
    constructor <;> trivial

/-- Each label counts a distinct oracle. -/
inductive Access where
  | forward
  | inverse
  | member
  deriving DecidableEq

variable (e : Layout n d)

/-- Include the post-measurement membership test even when k=0. -/
def charge (a : Fin n) (k : ℕ) : Access → ℕ
  | .forward => direction true (preparedAAWord (slot e a) k)
  | .inverse => direction false (preparedAAWord (slot e a) k)
  | .member => preparedDataQueries (preparedAAWord (slot e a) k) + QueryCount (check e)

theorem tallies (a : Fin n) (k : ℕ) :
    (charge e a k .forward, charge e a k .inverse, charge e a k .member) =
    amplQueryLedger k := by
  have ha : (1 : Operator d) ∈ unitaryGroup (Fin d) ℂ := one_mem _
  have hq := (prepared_aa_separate_access_word 1 (slot e a) ∅ k ha).2.1
  obtain ⟨hf,hb⟩ := split_access (slot e a) k
  simp only [charge,amplQueryLedger,hf,hb,hq,(check_legal e).2.1]

theorem amount (a : Fin n) (k : ℕ) (q : Access) :
    charge e a k q = if q = .inverse then k else k+1 := by
  have h := tallies e a k
  simp only [amplQueryLedger,Prod.mk.injEq] at h
  cases q <;> simp [h.1,h.2.1,h.2.2]

/-- The charged word is valid and implements the circuit used in the
controller. In particular this statement holds for all completions of U. -/
theorem implementation {U : Operator n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (a x : Fin n) (k : ℕ) :
    PreparedCircuitValid (preparedAAWord (slot e a) k) ∧
    ApplyGate (evaluatePrepared (query e x) (extend e U) (preparedAAWord (slot e a) k))
      (Ket (slot e a)) =
    Run (query e x) (preparedAACircuit (extend e U) (slot e a) k) (Ket (slot e a)) := by
  have hh := prepared_aa_separate_access_word (extend e U) (slot e a)
    {slot e x} k (unitary e hu)
  rw [marked]
  exact ⟨hh.1,hh.2.2.2.2.2⟩

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
