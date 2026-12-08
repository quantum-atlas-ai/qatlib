/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationMuxWord

@[expose] public section

/-!
# Addressed classical gates in the phase readout basis

The one-wire Pauli `X`, `τ`, and `∧τ` implement the reversible Boolean
basis of [Kitaev1995], Sections 2.1 and 2.4. Their addressed matrix words
act on computational-basis registers and support exact uncomputation.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- One single-wire `X` or an addressed source toggle. -/
abbrev PhaseClassicalGate (n : ℕ) := Sum (Fin n) (PhaseToggle n)

/-- The register coordinate modified by the gate. -/
def phaseClassicalTarget {n : ℕ} : PhaseClassicalGate n → Fin n
  | .inl t => t
  | .inr (.tau _ t _) => t
  | .inr (.andTau _ _ t _ _ _) => t

/-- The input coordinates read to decide whether the gate toggles. -/
def phaseClassicalControls {n : ℕ} : PhaseClassicalGate n → List (Fin n)
  | .inl _ => []
  | .inr (.tau a _ _) => [a]
  | .inr (.andTau a b _ _ _ _) => [a, b]

/-- The Boolean bit XORed into the target by the gate. -/
def phaseClassicalValue {n : ℕ} (g : PhaseClassicalGate n) (x : Reg n) : Bool :=
  match g with
  | .inl _ => true
  | .inr (.tau a _ _) => x a
  | .inr (.andTau a b _ _ _ _) => x a && x b

/-- Applies an addressed gate to a Boolean register. -/
def phaseClassicalStep {n : ℕ} (g : PhaseClassicalGate n) (x : Reg n) : Reg n :=
  Function.update x (phaseClassicalTarget g)
    (x (phaseClassicalTarget g) ^^ phaseClassicalValue g x)

/-- The target receives the old bit XORed with the gate's control value. -/
theorem phase_classical_step_target {n : ℕ} (g : PhaseClassicalGate n) (x : Reg n) :
    phaseClassicalStep g x (phaseClassicalTarget g) =
      (x (phaseClassicalTarget g) ^^ phaseClassicalValue g x) :=
  Function.update_self _ _ _

/-- A gate modifies only its target. -/
theorem phase_classical_step_other {n : ℕ} (g : PhaseClassicalGate n) (x : Reg n)
    (i : Fin n) (hi : i ≠ phaseClassicalTarget g) :
    phaseClassicalStep g x i = x i :=
  Function.update_of_ne hi _ _

/-- The control value depends only on the listed control wires. -/
theorem phase_classical_value_congr {n : ℕ} (g : PhaseClassicalGate n) (x y : Reg n)
    (h : ∀ i ∈ phaseClassicalControls g, x i = y i) :
    phaseClassicalValue g x = phaseClassicalValue g y := by
  rcases g with t | g
  · rfl
  cases g with
  | tau a t hat => exact h a (.head _)
  | andTau a b t hab hat hbt =>
    change (x a && x b) = (y a && y b)
    rw [h a (.head _), h b (.tail _ (.head _))]

/-- The target is outside the control list of a legal gate. -/
theorem phase_classical_target_not_control {n : ℕ} (g : PhaseClassicalGate n) :
    phaseClassicalTarget g ∉ phaseClassicalControls g := by
  rcases g with t | g
  · simp [phaseClassicalTarget, phaseClassicalControls]
  cases g with
  | tau a t hat => simp [phaseClassicalTarget, phaseClassicalControls, hat.symm]
  | andTau a b t hab hat hbt => simp [phaseClassicalTarget, phaseClassicalControls, hat.symm, hbt.symm]

/-- Every addressed classical gate is its own inverse. -/
theorem phase_classical_step_involutive {n : ℕ} (g : PhaseClassicalGate n) :
    Function.Involutive (phaseClassicalStep g) := by
  intro x
  have hvalue : phaseClassicalValue g (phaseClassicalStep g x) = phaseClassicalValue g x := by
    apply phase_classical_value_congr
    intro i hi
    exact phase_classical_step_other g x i
      (fun he => phase_classical_target_not_control g (he ▸ hi))
  funext i
  by_cases hi : i = phaseClassicalTarget g
  · rw [hi]
    simp only [phase_classical_step_target, hvalue, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  · rw [phase_classical_step_other g _ _ hi, phase_classical_step_other g _ _ hi]

/-- The corresponding addressed unitary in the source basis. -/
noncomputable def phaseClassicalMatrix {n : ℕ} : PhaseClassicalGate n → Matrix (Reg n) (Reg n) ℂ
  | .inl t => wireGate n t PauliX
  | .inr g => g.matrix

/-- Each addressed matrix is unitary. -/
theorem phase_classical_matrix_unitary {n : ℕ} (g : PhaseClassicalGate n) :
    phaseClassicalMatrix g ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rcases g with t | g
  · exact wireGate_unitary n t PauliX pauliX_unitary
  · exact phase_toggle_unitary g

/-- The addressed matrix sends each basis ket to the Boolean update. -/
theorem phase_classical_step_on_ket {n : ℕ} (g : PhaseClassicalGate n) (x : Reg n) :
    ApplyGate (phaseClassicalMatrix g) (Ket x) = Ket (phaseClassicalStep g x) := by
  rcases g with t | g
  · change ApplyGate (wireGate n t PauliX) (Ket x) =
      Ket (Function.update x t (x t ^^ true))
    rw [applyGate_wireGate_ket]
    cases x t <;> simp [PauliX, permMatrix]
  cases g with
  | tau a t hat => exact applyGate_cnotGate_ket n a t hat x
  | andTau a b t _ hat hbt =>
    exact applyGate_permMatrix_ket (toffoliUpdate_involutive a b t hat hbt) x

/-- Runs an addressed Boolean word in list order. -/
def phaseRunClassical {n : ℕ} : List (PhaseClassicalGate n) → Reg n → Reg n
  | [], x => x
  | g :: gs, x => phaseRunClassical gs (phaseClassicalStep g x)

/-- The unitary matrix word of the same addressed gates. -/
noncomputable def phaseClassicalCircuit {n : ℕ} (gs : List (PhaseClassicalGate n)) : Circuit (Reg n) :=
  gs.map fun g => Step.gate (phaseClassicalMatrix g)

/-- The matrix word is unitary and has exactly one ordinary gate per
addressed instruction and no queries. -/
theorem phase_classical_circuit_resources {n : ℕ} (gs : List (PhaseClassicalGate n)) :
    IsUnitaryCircuit (phaseClassicalCircuit gs) ∧ GateCount (phaseClassicalCircuit gs) = gs.length ∧
      QueryCount (phaseClassicalCircuit gs) = 0 := by
  induction gs with
  | nil => simp [phaseClassicalCircuit]
  | cons g gs ih =>
    simpa only [phaseClassicalCircuit, List.map_cons, isUnitaryCircuit_gate, GateCount, QueryCount,
      List.length_cons] using
      And.intro (And.intro (phase_classical_matrix_unitary g) ih.1)
        (And.intro (congrArg (·+1) ih.2.1) ih.2.2)

/-- The matrix word acts on kets exactly as the Boolean word acts on registers. -/
theorem phase_classical_circuit_on_ket {n : ℕ} (gs : List (PhaseClassicalGate n)) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (phaseClassicalCircuit gs) (Ket x) =
      Ket (phaseRunClassical gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [phaseClassicalCircuit, List.map_cons, Run, phase_classical_step_on_ket, phaseRunClassical]
    exact ih _

/-- Runs a concatenated word by running its two parts in order. -/
theorem phase_run_classical_append {n : ℕ} (gs hs : List (PhaseClassicalGate n)) (x : Reg n) :
    phaseRunClassical (gs ++ hs) x = phaseRunClassical hs (phaseRunClassical gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Reversing an addressed word exactly undoes it. -/
theorem phase_run_classical_reverse {n : ℕ} (gs : List (PhaseClassicalGate n)) (x : Reg n) :
    phaseRunClassical gs.reverse (phaseRunClassical gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, phase_run_classical_append]
    change phaseClassicalStep g (phaseRunClassical gs.reverse
      (phaseRunClassical gs (phaseClassicalStep g x))) = x
    rw [ih]
    exact phase_classical_step_involutive g x

/-- A word leaves any coordinate outside its set of targets unchanged. -/
theorem phase_run_classical_other {n : ℕ} (gs : List (PhaseClassicalGate n)) (x : Reg n)
    (i : Fin n) (hi : ∀ g ∈ gs, i ≠ phaseClassicalTarget g) :
    phaseRunClassical gs x i = x i := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [phaseRunClassical, ih _ (fun k hk => hi k (.tail _ hk))]
    exact phase_classical_step_other g x i (hi g (.head _))

/-- Agreement on a set of wires survives a word whose targets and
controls all lie in that set. -/
theorem phase_run_classical_congr_on {n : ℕ} (gs : List (PhaseClassicalGate n))
    (P : Fin n → Prop) (x y : Reg n)
    (hg : ∀ g ∈ gs, P (phaseClassicalTarget g) ∧ ∀ i ∈ phaseClassicalControls g, P i)
    (hx : ∀ i, P i → x i = y i) : ∀ i, P i → phaseRunClassical gs x i = phaseRunClassical gs y i := by
  induction gs generalizing x y with
  | nil => exact hx
  | cons g gs ih =>
    have hhead := hg g (.head _)
    apply ih _ _ (fun u hu => hg u (.tail _ hu))
    intro i hi
    by_cases ht : i = phaseClassicalTarget g
    · rw [ht]
      simp only [phaseClassicalStep, Function.update_self, hx _ hhead.1,
        phase_classical_value_congr g x y (fun j hj => hx _ (hhead.2 _ hj))]
    · rw [phase_classical_step_other g x i ht, phase_classical_step_other g y i ht]
      exact hx i hi

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
