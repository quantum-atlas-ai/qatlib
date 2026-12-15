/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary

@[expose] public section

/-!
# The source classical gate word for one bit of phase selection

[Kitaev1995], Sections 2.1 and 2.4, use local XOR and controlled XOR gates
as part of the source quantum basis. One bit of the candidate selector can
be XORed into a separate destination with three of these gates.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A source `τ` or `∧τ` with its ordered, distinct wire addresses. -/
inductive PhaseToggle (n : ℕ) where
  | tau (a t : Fin n) (hat : a ≠ t)
  | andTau (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

/-- The locked register matrix of the addressed source gate. -/
noncomputable def PhaseToggle.matrix {n : ℕ} : PhaseToggle n → Matrix (Reg n) (Reg n) ℂ
  | .tau a t _ => cnotGate n a t
  | .andTau a b t _ _ _ => toffoliGate a b t

/-- An addressed source toggle has a unitary matrix. -/
theorem phase_toggle_unitary {n : ℕ} (g : PhaseToggle n) :
    g.matrix ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases g with
  | tau a t hat => exact cnotGate_unitary n a t hat
  | andTau a b t _ hat hbt => exact toffoliGate_unitary a b t hat hbt

/-- The ordered reversible mux word. The low arm, the high controlled arm,
and the low controlled arm are XORed into the destination. -/
def phaseMuxToggleWord {n : ℕ} (s a b t : Fin n) (hsa : s ≠ a) (hsb : s ≠ b)
    (hst : s ≠ t) (hat : a ≠ t) (hbt : b ≠ t) : List (PhaseToggle n) :=
  [.tau b t hbt, .andTau s a t hsa hst hat, .andTau s b t hsb hst hbt]

/-- The mux circuit contains the actual three addressed matrix gates. -/
noncomputable def phaseMuxCircuit {n : ℕ} (s a b t : Fin n) (hsa : s ≠ a) (hsb : s ≠ b)
    (hst : s ≠ t) (hat : a ≠ t) (hbt : b ≠ t) : Circuit (Reg n) :=
  (phaseMuxToggleWord s a b t hsa hsb hst hat hbt).map (fun g => Step.gate g.matrix)

/-- The mux word uses one source `τ`, two source `∧τ`, and zero queries. -/
theorem phase_mux_circuit_resources {n : ℕ} (s a b t : Fin n) (hsa : s ≠ a) (hsb : s ≠ b)
    (hst : s ≠ t) (hat : a ≠ t) (hbt : b ≠ t) :
    let c := phaseMuxCircuit s a b t hsa hsb hst hat hbt
    IsUnitaryCircuit c ∧ GateCount c = 3 ∧ QueryCount c = 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro U hU
  change Step.gate U ∈ (phaseMuxToggleWord s a b t hsa hsb hst hat hbt).map _ at hU
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hU
  cases hg
  exact phase_toggle_unitary g

/-- On a basis register the three source gates XOR the same Boolean mux
expression used in the candidate scan into the destination. The expression
is correct for either initial destination bit, and the other wires stay fixed. -/
theorem phase_mux_circuit_on_ket {n : ℕ} (s a b t : Fin n) (hsa : s ≠ a) (hsb : s ≠ b)
    (hst : s ≠ t) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (phaseMuxCircuit s a b t hsa hsb hst hat hbt) (Ket x) =
      Ket (Function.update x t (x t ^^ (x b ^^ (x s && (x a ^^ x b))))) := by
  simp only [phaseMuxCircuit, phaseMuxToggleWord, List.map_cons, List.map_nil, PhaseToggle.matrix, Run]
  rw [applyGate_cnotGate_ket n b t hbt]
  simp only [toffoliGate, applyGate_permMatrix_ket (toffoliUpdate_involutive s a t hst hat),
    applyGate_permMatrix_ket (toffoliUpdate_involutive s b t hst hbt)]
  congr 1
  funext i
  by_cases hi : i = t
  · subst i
    simp only [toffoliUpdate, Function.update_self, Function.update_of_ne hst,
      Function.update_of_ne hat, Function.update_of_ne hbt]
    cases (x s) <;> cases (x a) <;> cases (x b) <;> cases (x t) <;> rfl
  · simp [toffoliUpdate, Function.update_of_ne hi]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
