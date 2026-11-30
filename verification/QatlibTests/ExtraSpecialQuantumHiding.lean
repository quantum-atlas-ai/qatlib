/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ExtraSpecHSP07.MainResults.QuantumHidingStates

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.ExtraSpecHSP07.MainResults
open Qatlib.Papers.ExtraSpecHSP07.MainResults

noncomputable section

variable {G : Type} [Group G] [Fintype G] {p : ℕ}

example (S : SheetData G 11) (a : Fin 4 → G) :
    (1 / 11 : ℝ) ≤ MeasureProb (labeledSheetState S a) (goodSet 11 ×ˢ Finset.univ) := by
  have h := good_label_probability S (by decide) a
  norm_num at h ⊢
  exact h

example [DecidableEq G] (S : SheetData G p) (W : WeylData G p) (hz : S.z = W.z)
    (a : Fin 4 → G) (u : Fin 4 → ZMod p) (j : Fin 4 → (ZMod p)ˣ)
    (g g' : G) (h : g⁻¹ * g' ∉ S.HZ) :
    let C := sheetTranslationCircuit W j
    QueryCount C = 0 ∧ GateCount C = 1 ∧
      Inner (quantumSheet S W a u j g) (quantumSheet S W a u j g') = 0 :=
  ⟨(controlled_sheet_run S W a u j g).2.1, (controlled_sheet_run S W a u j g).2.2.1,
    quantum_sheet_orthogonal S hz a u j h⟩

example (S : SheetData G p) (W : WeylData G p) (hz : S.z = W.z) (a : Fin 4 → G)
    (u : Fin 4 → ZMod p) (j : Fin 4 → (ZMod p)ˣ) (hw : IsWitness p u j)
    (g g' : G) (h : g⁻¹ * g' ∈ S.HZ) :
    Inner (quantumSheet S W a u j g) (quantumSheet S W a u j g') = 1 := by
  classical
  rw [quantum_sheet_gram S hz a hw, ite_eq_left h]
