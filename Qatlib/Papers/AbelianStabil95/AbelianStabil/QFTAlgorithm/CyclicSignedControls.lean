/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseAddressedGates

@[expose] public section

/-!
# Native binary-pattern controls

[Kitaev1995], Section 5. The recursive prefix rotations use
controls that can be either one or zero. Toggle the zero
controls, apply the native all-ones controlled one-qubit
instruction, and reverse the earlier toggles.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The ordered X instructions on the control addresses requiring a zero. -/
def cyclicNegativeControlWord {m N : ℕ} (c : Fin m ↪ Fin N) (pat : Reg m) :
    List (PhaseClassicalGate N) :=
  (((List.finRange m).filter fun i => !(pat i)).map fun i => .inl (c i))

/-- A distinct selected address is toggled exactly when its own X occurs. -/
private theorem cyclic_control_flips_at {m N : ℕ} (c : Fin m ↪ Fin N)
    (js : List (Fin m)) (hd : js.Nodup) (x : Reg N) (i : Fin m) :
    phaseRunClassical (js.map fun j => .inl (c j)) x (c i) =
      if i ∈ js then !(x (c i)) else x (c i) := by
  induction js generalizing x with
  | nil => simp [phaseRunClassical]
  | cons j js ih =>
    obtain ⟨hj,hdl⟩ := List.nodup_cons.mp hd
    by_cases he : i = j
    · subst i
      simp only [List.map_cons,phaseRunClassical,ih hdl _,
        ite_eq_right hj,List.mem_cons_self,ite_true]
      change phaseClassicalStep (.inl (c j)) x (phaseClassicalTarget (.inl (c j))) = _
      rw [phase_classical_step_target]
      change (x (c j) ^^ true) = !(x (c j))
      cases x (c j) <;> rfl
    · have hi : c i ≠ phaseClassicalTarget (.inl (c j)) := fun h => he (c.injective h)
      simp only [List.map_cons,phaseRunClassical,ih hdl _,
        phase_classical_step_other _ _ _ hi,List.mem_cons,he,false_or]

/-- The negative mask converts a control bit into the test for its required value. -/
theorem cyclic_negative_control_bit {m N : ℕ} (c : Fin m ↪ Fin N) (pat : Reg m)
    (x : Reg N) (i : Fin m) :
    phaseRunClassical (cyclicNegativeControlWord c pat) x (c i) = (x (c i) == pat i) := by
  unfold cyclicNegativeControlWord
  rw [cyclic_control_flips_at c _ ((List.nodup_finRange _).filter _) x i]
  simp only [List.mem_filter,List.mem_finRange,true_and]
  cases pat i <;> cases x (c i) <;> rfl

/-- Toggling any list of wires other than t commutes with replacing the bit at t. -/
private theorem cyclic_x_list_update {N : ℕ} (js : List (Fin N)) (t : Fin N) (ht : t ∉ js)
    (x : Reg N) (b : Bool) :
    phaseRunClassical (js.map Sum.inl) (Function.update x t b) =
      Function.update (phaseRunClassical (js.map Sum.inl) x) t b := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    have hne : t ≠ j := fun h => ht (List.mem_cons.mpr (.inl h))
    have ht' : t ∉ js := fun h => ht (List.mem_cons.mpr (.inr h))
    change phaseRunClassical (js.map Sum.inl)
      (Function.update (Function.update x t b) j ((Function.update x t b) j ^^ true)) = _
    rw [Function.update_of_ne hne.symm,Function.update_comm hne,ih ht']
    rfl

/-- Executing such a list transports both amplitudes of an unmodified target qubit. -/
private theorem cyclic_run_x_fiber {N : ℕ} (js : List (Fin N)) (t : Fin N) (ht : t ∉ js)
    (x : Reg N) (v : QState Bool) :
    Run 1 (phaseClassicalCircuit (js.map Sum.inl)) (multiWireState t x v) =
      multiWireState t (phaseRunClassical (js.map Sum.inl) x) v := by
  simp only [multiWireState,run_denote,reflectionApplyGate_add,reflectionApplyGate_smul]
  simp only [← run_denote,phase_classical_circuit_on_ket,cyclic_x_list_update js t ht]

/-- A unitary controlled by an arbitrary binary pattern has a
uniform quadratic native word on any distinct controls and target. -/
theorem cyclic_native_signed_control {m N : ℕ} (c : Fin m ↪ Fin N)
    (t : Fin N) (ht : ∀ i, c i ≠ t) (pat : Reg m)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ word : Circuit (Reg N), IsUnitaryCircuit word ∧ QueryCount word = 0 ∧
      GateCount word ≤ 256*(m+1)^2+2*m ∧
      ∀ x : Reg N, ∀ v : QState Bool,
        Run 1 word (multiWireState t x v) =
          multiWireState t x (ApplyGate (if ∀ i, x (c i) = pat i then U else 1) v) := by
  let c' : ℕ → Fin N := fun i => if h : i < m then c ⟨i,h⟩ else t
  have hci : Set.InjOn c' (Set.Iio m) := by
    intro a ha b hb h
    change a < m at ha
    change b < m at hb
    change (if h : a < m then c ⟨a,h⟩ else t) = (if h : b < m then c ⟨b,h⟩ else t) at h
    rw [dite_eq_left ha,dite_eq_left hb] at h
    exact congrArg Fin.val (c.injective h)
  have hct (i : ℕ) (hi : i < m) : c' i ≠ t := by
    simp [c',hi,ht]
  obtain ⟨B,hB,hBd,hBr⟩ := noWork_multi_control_wire_table m c' t hci hct U hU
  let js := (((List.finRange m).filter fun i => !(pat i)).map c)
  let A := phaseClassicalCircuit (js.map Sum.inl)
  let D := phaseClassicalCircuit (js.reverse.map Sum.inl)
  have hJ : t ∉ js := by
    intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact ht i hi
  have hJ' : t ∉ js.reverse := fun h => hJ (List.mem_reverse.mp h)
  have hlen : js.length ≤ m := by
    change (((List.finRange m).filter fun i => !(pat i)).map c).length ≤ m
    rw [List.length_map]
    exact (List.length_filter_le ..).trans_eq (show (List.finRange m).length = m by simp)
  have hBunit := (local_reflection_gate_support_unitarity_counts N B hB).1
  obtain ⟨hA,hAg,hAq⟩ := phase_classical_circuit_resources (js.map Sum.inl)
  obtain ⟨hD,hDg,hDq⟩ := phase_classical_circuit_resources (js.reverse.map Sum.inl)
  change QueryCount A = 0 at hAq
  change QueryCount D = 0 at hDq
  have hAg' : GateCount A = js.length := by
    change GateCount A = (js.map Sum.inl).length at hAg
    simpa only [List.length_map] using hAg
  have hDg' : GateCount D = js.length := by
    change GateCount D = (js.reverse.map Sum.inl).length at hDg
    simpa only [List.length_map,List.length_reverse] using hDg
  refine ⟨A++reflectionCompile B++D,?_,?_,?_,?_⟩
  · exact (isUnitaryCircuit_append _ _).mpr ⟨(isUnitaryCircuit_append _ _).mpr ⟨hA,hBunit⟩,hD⟩
  · rw [queryCount_append,queryCount_append,hAq,hDq,queryCount_reflectionCompile]
  · rw [gateCount_append,gateCount_append,gateCount_reflectionCompile,hAg',hDg']
    omega
  · intro x v
    let z := phaseRunClassical (js.map Sum.inl) x
    have hz : noWorkPrefixAnd (fun i => z (c' i)) m = true ↔ ∀ i, x (c i) = pat i := by
      rw [noWorkPrefixAnd,List.all_eq_true]
      have hmem (i : ℕ) (hi : i < m) : z (c' i) = (x (c ⟨i,hi⟩) == pat ⟨i,hi⟩) := by
        change z (if h : i < m then c ⟨i,h⟩ else t) = _
        rw [dite_eq_left hi]
        have hx : js.map Sum.inl = cyclicNegativeControlWord c pat := by
          simp only [js,List.map_map]
          rfl
        unfold z
        rw [hx,cyclic_negative_control_bit]
      constructor
      · intro h i
        have hh := h i.val (List.mem_range.mpr i.isLt)
        rw [hmem i.val i.isLt] at hh
        exact of_decide_eq_true (by simpa using hh)
      · intro h i hi
        have he := List.mem_range.mp hi
        rw [hmem i he,h ⟨i,he⟩]
        simp
    have hrestore : phaseRunClassical (js.reverse.map Sum.inl) z = x := by
      simpa only [List.map_reverse] using phase_run_classical_reverse (js.map Sum.inl) x
    rw [run_append,run_append,cyclic_run_x_fiber js t hJ, hBr]
    change Run 1 D (multiWireState t z
      (ApplyGate (if noWorkPrefixAnd (fun i => z (c' i)) m then U else 1) v)) = _
    rw [cyclic_run_x_fiber js.reverse t hJ',hrestore]
    congr 2
    exact if_congr hz rfl rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
