/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.PhaseTrace

/-!
# Clifford and T expansion of every conjunction rung

For Eq. (210) of [GluzaEtAl2024ImagDBrak] we first expand a ladder of
temporary logical ANDs, including the last flag. The two alternatives
differ in how the flags are erased. Both are related to the existing
register operators by exact matrix identities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.NativeLadder

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open FlagErase PhaseTrace

/-- Basis flips for the all-zero condition. -/
def flips (n : ℕ) : ℕ → Trace (n + (n - 1))
  | 0 => []
  | m+1 => flips n m ++ if h : m < n then emit [.x (reflectionDataWire n ⟨m,h⟩)] else []

/-- None of the data X gates consume T gates, measurements or variable phases. -/
theorem flips_spec (n m : ℕ) : Costs (flips n m) 0 0 0 0 ∧
    effect (flips n m) = reflectionProgramMatrix (reflectionFlipPrefix n m) := by
  induction m with
  | zero => exact ⟨empty_cost,rfl⟩
  | succ m ih =>
    rw [flips, reflectionFlipPrefix, effect_append, reflectionProgramMatrix_append, ih.2]
    split
    · refine ⟨ih.1.append (flip_cost _),?_⟩
      rw [effect_emit]
      rfl
    · exact ⟨ih.1.append empty_cost,rfl⟩

/-- One Margolus rung at the physical addresses of the conjunction ladder. -/
def rung (n : ℕ) (i : Fin (n-1)) : Trace (n + (n-1)) :=
  relative (controls n i).1 (controls n i).2 (reflectionWorkWire n i)

/-- Compute a prefix of flags, first to last. -/
def climb (n : ℕ) : ℕ → Trace (n + (n-1))
  | 0 => []
  | m+1 => climb n m ++ if h : m < n-1 then rung n ⟨m,h⟩ else []

/-- Uncompute the prefix coherently, last to first. -/
def descend (n : ℕ) : ℕ → Trace (n + (n-1))
  | 0 => []
  | m+1 => (if h : m < n-1 then rung n ⟨m,h⟩ else []) ++ descend n m

/-- The native ladder has four T and three CZ gates per forward rung.
The matrix equality is on the full register. -/
theorem climb_spec (n m : ℕ) (hm : m ≤ n-1) :
    Costs (climb n m) (4*m) (3*m) 0 0 ∧
    effect (climb n m) = reflectionProgramMatrix (ladder n m) := by
  induction m with
  | zero => exact ⟨empty_cost,rfl⟩
  | succ m ih =>
    have h : m < n-1 := hm
    obtain ⟨_,ha,hb⟩ := controls_distinct n ⟨m,h⟩
    obtain ⟨hc,he⟩ := ih h.le
    rw [climb, ladder, dite_eq_left h, dite_eq_left h, Nat.mul_succ, Nat.mul_succ]
    refine ⟨hc.append (relative_cost ha hb),?_⟩
    rw [effect_append, rung, relative_matrix, he, reflectionProgramMatrix_append, andRung_eq]

/-- Every coherent inverse rung also costs four T and three CZ gates. -/
theorem descend_spec (n m : ℕ) (hm : m ≤ n-1) :
    Costs (descend n m) (4*m) (3*m) 0 0 ∧
    effect (descend n m) = reflectionProgramMatrix (reflectionAdjoint (ladder n m)) := by
  induction m with
  | zero => exact ⟨empty_cost,rfl⟩
  | succ m ih =>
    have h : m < n-1 := hm
    obtain ⟨_,ha,hb⟩ := controls_distinct n ⟨m,h⟩
    obtain ⟨hc,he⟩ := ih h.le
    rw [descend, ladder, dite_eq_left h, dite_eq_left h, Nat.mul_succ, Nat.mul_succ,
      Nat.add_comm _ 4, Nat.add_comm _ 3]
    refine ⟨(relative_cost ha hb).append hc,?_⟩
    have hadj {k : ℕ} (gs hs : List (ReflectionGate k)) :
        reflectionAdjoint (gs ++ hs) = reflectionAdjoint hs ++ reflectionAdjoint gs := by
      simp [reflectionAdjoint]
    rw [effect_append, rung, relative_matrix, he, hadj, reflectionProgramMatrix_append,
      andRung_eq, sourceRelativeToffoliSteps_adjoint]

/-- Measure the computed flags in reverse order, resetting and correcting
the controls according to the specified record. -/
def readBack (n : ℕ) (bits : Reg (n-1)) : ℕ → Trace (n + (n-1))
  | 0 => []
  | m+1 =>
    (if h : m < n-1 then
      let i : Fin (n-1) := ⟨m,h⟩
      erase (controls n i).1 (controls n i).2 (reflectionWorkWire n i) (bits i)
    else []) ++ readBack n bits m

/-- Exact measured branch matrix, with one measurement but no T gate
for each erased flag. The conditional CZ count depends on the record. -/
theorem readback_spec (n : ℕ) (bits : Reg (n-1)) (m : ℕ) (hm : m ≤ n-1) :
    Costs (readBack n bits m) 0 (correctionCost n bits m) m 0 ∧
    effect (readBack n bits m) = decoder n bits m := by
  induction m with
  | zero => exact ⟨empty_cost,rfl⟩
  | succ m ih =>
    have h : m < n-1 := hm
    obtain ⟨hc,he⟩ := ih h.le
    rw [readBack, decoder, correctionCost, dite_eq_left h, dite_eq_left h, dite_eq_left h]
    dsimp only
    rw [feedback_cost, Nat.add_comm (correctionCost _ _ _), Nat.add_comm m 1]
    refine ⟨(erase_cost (controls_distinct n ⟨m,h⟩).1 _ _).append hc,?_⟩
    rw [effect_append, erase_matrix, he]

end Qatlib.Papers.ImagDBrak24.MainResults.NativeLadder
