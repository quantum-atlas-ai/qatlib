/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.ExpLearnHuang21.QuantumMemory.ReadoutCost
import Qatlib.Papers.MolteniIdent25.Identification.AdviceVerification
import Qatlib.Papers.MolteniIdent25.Identification.BitReadout
import Qatlib.Papers.MolteniObs24.ObservablePAC.ClockNormalization

open Qatlib.Papers.MolteniIdent25 Qatlib.Papers.ExpLearnHuang21
open Qatlib.Papers.MolteniObs24 Qatlib.Papers.Connectivity14.MainResults
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.PauliClifford.PauliAlgebra
open scoped Matrix

example : (predictWithAdvice (fun _ => false) [(true,false)] true) = (false,none) := by decide

example : (predictWithAdvice (fun _ => true) [(true,false)] false) =
    (false,some [(false,false),(true,false)]) := by decide

example : bellPauliSign .Y (false,false) = -1 ∧ bellPauliSign .Y (true,false) = 1 :=
  ⟨rfl,rfl⟩

example : (HamiltonianEvolution (twoLevelH 0 (1/2)) (-Real.pi) *ᵥ twoKet1) 0 ≠ 1 := by
  rw [halved_clock_endpoint_phase]
  intro h
  have him := congrArg Complex.im h
  simp at him
