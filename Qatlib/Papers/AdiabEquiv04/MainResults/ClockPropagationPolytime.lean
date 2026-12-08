/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagationMachine

@[expose] public section

/-!
# Time bound for the uniform propagation address compiler

The propagation block addresses in [AharonovEtAl2007Adiabatic],
Theorem 3.1, are produced by the finite machine of
`Qatlib.Papers.AdiabEquiv04.MainResults.propagationCompiler`.
The cost bound counts native transitions, and the output is exactly
the propagation portion of the physical endpoint address encoding.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A unary address word has one bit per unit and one delimiter. -/
private theorem address_word_length (n : ℕ) : (ClockTermCode.unaryWord n).length = n + 1 := by
  simp [ClockTermCode.unaryWord]

/-- Each gate contributes two delimited fields, so there are at most as
many gates as input bits. -/
theorem gate_count_le_wire_input_length (gates : List (ℕ × ℕ)) :
    gates.length ≤ (rawGateWireBits gates).length := by
  induction gates with
  | nil => simp [rawGateWireBits]
  | cons gate gates ih =>
    simp only [rawGateWireBits, List.flatMap_cons, List.length_append,
      List.length_cons, gateWireWords, address_word_length] at *
    omega

/-- Starting at any gate index, the gate loop performs a quadratic
number of index transitions and reads each of the raw input bits once. -/
private theorem propagation_loop_steps_le (index : ℕ) (gates : List (ℕ × ℕ)) :
    propagationLoopSteps index gates ≤ gates.length * (2 * (index + gates.length) + 3) +
      (rawGateWireBits gates).length := by
  induction gates generalizing index with
  | nil => simp [propagationLoopSteps, rawGateWireBits]
  | cons gate rest ih =>
    obtain ⟨first, second⟩ := gate
    have h := ih (index + 1)
    simp only [propagationLoopSteps, rawGateWireBits, List.flatMap_cons, List.length_append,
      gateWireWords, address_word_length, List.length_cons] at *
    nlinarith

/-- The length of the address stream controls the actual time needed
by the machine's final reversal phase. -/
private theorem propagation_address_length_le (index : ℕ) (gates : List (ℕ × ℕ)) :
    (propagationAddressBitsFrom index gates).length ≤ gates.length * (index + gates.length + 5) +
      (rawGateWireBits gates).length := by
  induction gates generalizing index with
  | nil => simp [propagationAddressBitsFrom, rawGateWireBits]
  | cons gate rest ih =>
    obtain ⟨first, second⟩ := gate
    have h := ih (index + 1)
    simp only [propagationAddressBitsFrom, rawGateWireBits, List.flatMap_cons, List.length_append,
      gateWireWords, address_word_length, List.length_cons] at *
    nlinarith

/-- The native step bound is quadratic in the raw input bit length. -/
theorem propagation_compiler_steps_le (gates : List (ℕ × ℕ)) :
    let p := (rawGateWireBits gates).length
    PropagationMachineProof.totalSteps gates ≤ 3 * p ^ 2 + 12 * p + 3 := by
  intro p
  have hg : gates.length ≤ p := gate_count_le_wire_input_length gates
  have hG : propagationLoopSteps 0 gates ≤ p * (2 * p + 3) + p := by
    refine (propagation_loop_steps_le 0 gates).trans ?_
    rw [Nat.zero_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul hg (by omega)) p
  have hO : (propagationAddressBits gates).length ≤ p * (p + 5) + p := by
    unfold propagationAddressBits
    refine (propagation_address_length_le 0 gates).trans ?_
    rw [Nat.zero_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul hg (by omega)) p
  unfold PropagationMachineProof.totalSteps
  nlinarith

/-- A single fixed finite Turing machine produces the propagation
address stream in polynomial time in the raw circuit wire input. -/
noncomputable def propagationCompilerPolytime :
    TM2ComputableInPolyTime rawGateWireBits (id : List Bool → List Bool) propagationAddressBits where
  tm := propagationCompiler
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 3
  outputsFun gates := {
    steps := PropagationMachineProof.totalSteps gates
    evals_in_steps := by
      change (flip bind propagationCompiler.step)^[PropagationMachineProof.totalSteps gates]
        (some (initList propagationCompiler (List.map id (rawGateWireBits gates)))) =
        some (haltList propagationCompiler (List.map id (propagationAddressBits gates)))
      rw [List.map_id, List.map_id]
      exact propagation_compiler_runs gates
    steps_le_m := by simpa using propagation_compiler_steps_le gates
  }

/-- The compiler uses consecutive indices in the order of `List.finRange`. -/
private theorem propagation_address_ofFn (m index : ℕ) (pair : Fin m → ℕ × ℕ) :
    propagationAddressBitsFrom index (List.ofFn pair) =
      (List.finRange m).flatMap (fun i =>
        ClockTermCode.unaryWord 3 ++ ClockTermCode.unaryWord (index + i.val) ++ gateWireWords (pair i)) := by
  induction m generalizing index with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, propagationAddressBitsFrom, ih, List.finRange_succ]
    simp only [List.flatMap_cons, List.flatMap_map, Fin.val_zero,
      Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]

/-- The output of the actual machine is exactly the previously verified
propagation term encoding for the supplied circuit wire table. -/
theorem propagation_compiler_matches_clock_code {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    propagationAddressBits (List.ofFn (fun i => ((wires i).1.val, (wires i).2.val))) =
      ClockTermCode.encode
        ((List.finRange L).map (fun i => ClockTermCode.propagation i (wires i).1 (wires i).2)) := by
  rw [propagationAddressBits, propagation_address_ofFn]
  simp [ClockTermCode.encode, List.flatMap_map, ClockTermCode.bits, ClockTermCode.words,
    gateWireWords, List.append_assoc]

/-- The unary input for a circuit on `n` wires has at most `2 n` bits
per two-wire gate. -/
theorem circuit_wire_bits_le {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    (rawGateWireBits (List.ofFn (fun i => ((wires i).1.val, (wires i).2.val)))).length ≤
      2 * n * L := by
  have hList (gates : List (ℕ × ℕ)) (h : ∀ g ∈ gates, g.1 < n ∧ g.2 < n) :
      (rawGateWireBits gates).length ≤ gates.length * (2 * n) := by
    induction gates with
    | nil => simp [rawGateWireBits]
    | cons g rest ih =>
      have hhead := h g List.mem_cons_self
      have htail := ih (fun q hq => h q (List.mem_cons_of_mem g hq))
      simp only [rawGateWireBits, List.flatMap_cons, List.length_append, gateWireWords,
        address_word_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hd : g.1 + 1 + (g.2 + 1) ≤ 2 * n := by omega
      exact (Nat.add_le_add hd htail).trans_eq (Nat.add_comm _ _)
  have hs := hList (List.ofFn (fun i => ((wires i).1.val, (wires i).2.val))) (by
    intro _ hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨(wires i).1.isLt, (wires i).2.isLt⟩)
  simpa only [List.length_ofFn, Nat.mul_comm L] using hs

/-- With at most two active wires per gate, the unary presentation is
quadratic in any circuit description length that counts every gate. -/
theorem active_circuit_wire_bits_le {n L p : ℕ} (wires : Fin L → Fin n × Fin n)
    (hActive : n ≤ 2 * L) (hp : L ≤ p) :
    (rawGateWireBits (List.ofFn (fun i => ((wires i).1.val, (wires i).2.val)))).length ≤
      4 * p ^ 2 := by
  calc
    _ ≤ 2 * n * L := circuit_wire_bits_le wires
    _ ≤ 2 * (2 * p) * p :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hActive.trans (Nat.mul_le_mul_left 2 hp))) hp
    _ = _ := by ring

end Qatlib.Papers.AdiabEquiv04.MainResults
