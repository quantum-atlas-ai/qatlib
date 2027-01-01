/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Conditioned
public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Accuracy
public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Selection

@[expose] public section

/-!
# Compiling every Hamiltonian, gain and rate label including its phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QuerySelector

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Seen)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Test layout budget cost)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D m l d : ℕ} {v : Fin D ≃ Reg n} {d₀ : I ↪ Reg b} {ctrl : I → Bool}
  {U V : Ω → Operator D}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank scale lists device input)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Letter)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (term)

variable {S : ℝ}

variable [Fintype I] [DecidableEq I] (hS : 0 < S)
    (ht : Test (Instance D m d S) d₀ v ctrl a)
include ht

/-- Apply a single controlled signed word from one list row. -/
theorem single (l : ℕ) (j : Option (Fin m)) (i : Fin (count d n l)) :
    Conditioned (device v m d S l) v d₀ ctrl a
      (fun ω => (SlotTerms.row v (scale S) l input j ω).gate i)
      (cost (device v m d S l) b n a) :=
  SlotTerms.program v (scale S) l input j ht i

/-- A rate label uses two selected words, with the first one
adjointed. Identity and zero-weight padding use the same layout. -/
theorem pair_bound (l : ℕ) (j : Option (Fin m)) (x : Label m (count d n l)) :
    Conditioned (device v m d S l) v d₀ ctrl a (fun ω => (lists v l hS ω).gate j x)
      (2*cost (device v m d S l) b n a) := by
  have hi := Conditioned.identity (device v m d S l) v d₀ ctrl a
  rcases j with _|j <;> rcases x with _|i|⟨p,s,t⟩
  · exact hi.mono (Nat.zero_le _)
  · exact (single ht l none i).mono (by omega)
  · rw [two_mul]
    exact (single ht l (some p) s).inverse.mul (single ht l (some p) t)
  · exact hi.mono (Nat.zero_le _)
  · exact (single ht l (some j) i).mono (by omega)
  · exact hi.mono (Nat.zero_le _)

/-- Charge both words and a computed phase. Its coefficient
is determined by known parameters and does not inspect the input. -/
theorem letter (l : ℕ) (t : ℝ) (x : Letter m (count d n l)) :
    Conditioned (device v m d S l) v d₀ ctrl a (fun ω => term (lists v l hS ω) t x)
      (3*cost (device v m d S l) b n a) := by
  let z := ((lists v l hS (blank D m d hS)).rows t).coeff x.1 x.2
  have he (ω : Instance D m d S) :
      term (lists v l hS ω) t x = coefficientPhase z • (lists v l hS ω).gate x.1 x.2 := by
    rw [term,phaseAbsorbed,SparseData.coefficients]
    rfl
  simp only [he]
  exact ((pair_bound hS ht l x.1 x.2).phased ht z).mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.QuerySelector
