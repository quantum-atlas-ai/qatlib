/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseBooleanLowering

@[expose] public section

/-!
# Clean compilation of an addressed Boolean circuit to the source basis

The compute, copy, and uncompute construction of [Kitaev1995], Lemma 1,
uses a separate `τ` for each output position. This module supplies the
actual gate word, its action on basis states, and its cost in the source
basis of Section 2.4.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Output wires are distinct from one another, and all result wires are
outside the output bank. Multiple outputs may read the same result wire. -/
structure PhaseOutputLayout (n m : ℕ) where
  read : Fin m → Fin n
  out : Fin m ↪ Fin n
  separate : ∀ i j, read i ≠ out j

/-- The ordinary `τ` gate copying one result bit by XOR. -/
def PhaseOutputLayout.copy {n m : ℕ} (l : PhaseOutputLayout n m) (j : Fin m) :
    PhaseClassicalGate n :=
  .inr (.tau (l.read j) (l.out j) (l.separate j j))

/-- One ordered copy gate per output wire. -/
def PhaseOutputLayout.copyWord {n m : ℕ} (l : PhaseOutputLayout n m) :
    List (PhaseClassicalGate n) :=
  (List.finRange m).map l.copy

/-- Every copy gate targets a wire in the output bank. -/
private theorem phase_copy_target_in_output {n m : ℕ} (l : PhaseOutputLayout n m)
    (g : PhaseClassicalGate n) (h : g ∈ l.copyWord) : ∃ j, phaseClassicalTarget g = l.out j := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact ⟨j, rfl⟩

/-- A list of distinct copy addresses XORs each selected result into its
position, even when the output register starts nonzero. -/
private theorem phase_copy_list_action {n m : ℕ} (l : PhaseOutputLayout n m)
    (js : List (Fin m)) (hn : js.Nodup) (x : Reg n) (j : Fin m) (hj : j ∈ js) :
    phaseRunClassical (js.map l.copy) x (l.out j) = (x (l.out j) ^^ x (l.read j)) := by
  induction js generalizing x with
  | nil => simp at hj
  | cons i js ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    have htar (k : Fin m) : phaseClassicalTarget (l.copy k) = l.out k := rfl
    simp only [List.map_cons, phaseRunClassical]
    by_cases hij : i = j
    · subst i
      have hother (g : PhaseClassicalGate n) (hg : g ∈ js.map l.copy) :
          l.out j ≠ phaseClassicalTarget g := by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        rw [htar]
        exact fun he => hnot ((l.out.injective he).symm ▸ hk)
      rw [phase_run_classical_other _ _ _ hother]
      exact phase_classical_step_target (l.copy j) x
    · have hj' : j ∈ js := by
        rcases List.mem_cons.mp hj with he | ht
        · exact False.elim (hij he.symm)
        · exact ht
      rw [ih hnd _ hj']
      rw [phase_classical_step_other _ _ _ (by rw [htar]; exact fun h => hij (l.out.injective h).symm),
        phase_classical_step_other _ _ _ (by rw [htar]; exact l.separate j i)]

/-- Copying every output bit XORs the result register into the target bank. -/
theorem phase_copy_word_action {n m : ℕ} (l : PhaseOutputLayout n m) (x : Reg n) (j : Fin m) :
    phaseRunClassical l.copyWord x (l.out j) = (x (l.out j) ^^ x (l.read j)) :=
  phase_copy_list_action l _ (List.nodup_finRange _) x j (List.mem_finRange j)

/-- Computes into work wires, copies each result, and reverses the same
local computational gates to clear the work wires. -/
def phaseCleanWord {n m : ℕ} (gs : List (PhaseBoolInstruction n)) (l : PhaseOutputLayout n m) :
    List (PhaseClassicalGate n) :=
  let work := phaseLowerBoolean gs
  work ++ l.copyWord ++ work.reverse

/-- The physically addressed quantum circuit for clean Boolean evaluation. -/
noncomputable def phaseCleanCircuit {n m : ℕ} (gs : List (PhaseBoolInstruction n))
    (l : PhaseOutputLayout n m) : Circuit (Reg n) :=
  phaseClassicalCircuit (phaseCleanWord gs l)

/-- The circuit uses no oracle call. Its exact length is twice that of the
lowered Boolean word plus one `τ` per output, and is at most `6L+m`. -/
theorem phase_clean_circuit_resources {n m : ℕ} (gs : List (PhaseBoolInstruction n))
    (l : PhaseOutputLayout n m) :
    let c := phaseCleanCircuit gs l
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      GateCount c = 2*(phaseLowerBoolean gs).length+m ∧ GateCount c ≤ 6*gs.length+m := by
  obtain ⟨hu, hg, hq⟩ := phase_classical_circuit_resources (phaseCleanWord gs l)
  have hl : (phaseCleanWord gs l).length = 2*(phaseLowerBoolean gs).length+m := by
    simp only [phaseCleanWord, PhaseOutputLayout.copyWord, List.length_append, List.length_map,
      List.length_finRange, List.length_reverse]
    omega
  have hb := phase_lower_boolean_length gs
  exact ⟨hu, hq, hg.trans hl, (hg.trans hl).le.trans (by omega)⟩

/-- With fresh zero-initialized Boolean result wires and a disjoint output
bank, the addressed circuit restores every wire outside the output bank
and XORs precisely the ordinary Boolean result into each output wire. -/
theorem phase_clean_circuit_on_ket {n m : ℕ} (gs : List (PhaseBoolInstruction n))
    (l : PhaseOutputLayout n m) (x : Reg n)
    (hfresh : (gs.map PhaseBoolInstruction.target).Nodup)
    (hzero : ∀ g ∈ gs, x g.target = false)
    (houtside : ∀ g ∈ gs, (∀ j, g.target ≠ l.out j) ∧
      ∀ i ∈ g.controls, ∀ j, i ≠ l.out j) :
    let y := phaseRunClassical (phaseCleanWord gs l) x
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (phaseCleanCircuit gs l) (Ket x) = Ket y ∧
      (∀ i, (∀ j, i ≠ l.out j) → y i = x i) ∧
      (∀ j, y (l.out j) = (x (l.out j) ^^ (phaseEvalBoolean gs x) (l.read j))) := by
  let P : Fin n → Prop := fun i => ∀ j, i ≠ l.out j
  let work := phaseLowerBoolean gs
  let u := phaseRunClassical work x
  let v := phaseRunClassical l.copyWord u
  have hw (g : PhaseClassicalGate n) (hg : g ∈ work) :
      P (phaseClassicalTarget g) ∧ ∀ i ∈ phaseClassicalControls g, P i := by
    change g ∈ gs.flatMap PhaseBoolInstruction.lower at hg
    obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg
    obtain ⟨ht, hc⟩ := (phase_lower_bool_shape a).2 g hga
    obtain ⟨hto, hco⟩ := houtside a ha
    exact ⟨ht.symm ▸ hto, fun i hi => hco i (hc i hi)⟩
  have hwr (g : PhaseClassicalGate n) (hg : g ∈ work.reverse) := hw g (List.mem_reverse.mp hg)
  have hvc (i : Fin n) (hi : P i) : v i = u i := by
    apply phase_run_classical_other
    intro g hg
    obtain ⟨j, hj⟩ := phase_copy_target_in_output l g hg
    rw [hj]
    exact hi j
  have hY : phaseRunClassical (phaseCleanWord gs l) x = phaseRunClassical work.reverse v := by
    change phaseRunClassical (work ++ l.copyWord ++ work.reverse) x = _
    rw [phase_run_classical_append, phase_run_classical_append]
  refine ⟨phase_classical_circuit_on_ket _ _, ?_, ?_⟩
  · intro i hi
    rw [hY]
    have h := phase_run_classical_congr_on work.reverse P v u hwr hvc i hi
    rw [h]
    exact congrFun (phase_run_classical_reverse work x) i
  · intro j
    rw [hY, phase_run_classical_other work.reverse v _ (fun g hg => ((hwr g hg).1 j).symm)]
    change phaseRunClassical l.copyWord u (l.out j) = _
    rw [phase_copy_word_action]
    have hout : u (l.out j) = x (l.out j) :=
      phase_run_classical_other work x _ (fun g hg => ((hw g hg).1 j).symm)
    rw [hout]
    change _ = (x (l.out j) ^^ (phaseEvalBoolean gs x) (l.read j))
    rw [show u = phaseEvalBoolean gs x from phase_lower_boolean_forward gs x hfresh hzero]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
