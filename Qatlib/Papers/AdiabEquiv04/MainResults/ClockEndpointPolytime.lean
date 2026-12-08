/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockEndpointMachineRun

@[expose] public section

/-!
# Polynomial-time production of both local endpoint descriptions

The bound measures transitions of one finite machine on a normalized
unary wire description. Its shared output refers to the circuit's
existing table of gate coefficients.
-/

set_option autoImplicit false

open Turing

namespace Qatlib.Papers.AdiabEquiv04.MainResults.EndpointMachine

/-- The unary representation consists of a true prefix and one terminator. -/
private theorem unary_length (n : ℕ) : (ClockTermCode.unaryWord n).length = n + 1 := by
  simp [ClockTermCode.unaryWord]

/-- Each encoded penalty record contains its tag and the unary index. -/
private theorem penalty_length_le (clock : Bool) (n : ℕ) :
    (penaltyAddressBits clock n).length ≤ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [penaltyAddressBits]
  | succ n ih =>
    have htag : (penaltyAddressTag clock).length ≤ 3 := by
      cases clock <;> decide
    simp only [penaltyAddressBits, List.length_append, unary_length]
    nlinarith

/-- The propagation stage counts at least one step per output bit. -/
private theorem propagation_output_le (gates : List (ℕ × ℕ)) :
    (propagationAddressBits gates).length ≤ PropagationMachineProof.totalSteps gates := by
  unfold PropagationMachineProof.totalSteps
  omega

/-- The exact native step count is bounded quadratically in the
length of the normalized input. -/
theorem steps_le (desc : ℕ × List (ℕ × ℕ)) :
    totalSteps desc ≤ 100 * ((inputBits desc).length + 1) ^ 2 := by
  let e := desc.2.length - 1
  let b := (rawGateWireBits desc.2).length
  let q := (inputBits desc).length + 1
  have hq : q = (desc.1 + 1) + (e + 1) + b + 1 := by
    simp only [q, inputBits, List.length_append, unary_length, e, b]
  have hqpos : 1 ≤ q := by omega
  have hqSq : q ≤ q ^ 2 := by
    simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left q hqpos
  have hs (m : ℕ) (h : m ≤ q) : m ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h _
  have hb := hs b (by omega)
  have hn := hs (desc.1 + 1) (by omega)
  have he := hs (e + 1) (by omega)
  have hprop₀ : PropagationMachineProof.totalSteps desc.2 ≤ 3 * b ^ 2 + 12 * b + 3 :=
    propagation_compiler_steps_le desc.2
  have hprop : PropagationMachineProof.totalSteps desc.2 ≤ 18 * q ^ 2 := by omega
  have hP := (propagation_output_le desc.2).trans hprop
  have hI := (penalty_length_le false desc.1).trans (Nat.mul_le_mul_left 2 hn)
  have hC := (penalty_length_le true e).trans (Nat.mul_le_mul_left 2 he)
  change (desc.1 + 1 + (e + 1) + PropagationMachineProof.totalSteps desc.2 +
      (desc.1 + 1) ^ 2 + (e + 1) ^ 2) +
    ((2 * (penaltyAddressBits true e).length + 2) + (2 * (penaltyAddressBits false desc.1).length + 2) +
      (2 * (propagationAddressBits desc.2).length + 2)) ≤ 100 * q ^ 2
  omega

/-- One uniform TM2 computes the shared endpoint description in
polynomial time on the specified input encoding. -/
noncomputable def compilerPoly :
    TM2ComputableInPolyTime inputBits (id : List Bool → List Bool) outputBits where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 100 * (Polynomial.X + 1) ^ 2
  outputsFun desc := {
    steps := totalSteps desc
    evals_in_steps := by
      change (flip bind machine.step)^[totalSteps desc]
        (some (initList machine (List.map id (inputBits desc)))) =
        some (haltList machine (List.map id (outputBits desc)))
      rw [List.map_id, List.map_id]
      exact runs desc
    steps_le_m := by simpa using steps_le desc
  }

/-- The gate wire table is given to the compiler as consecutive pairs. -/
def circuitInput {n L : ℕ} (wires : Fin L → Fin n × Fin n) : ℕ × List (ℕ × ℕ) :=
  (n, List.ofFn fun i => ((wires i).1.val, (wires i).2.val))

/-- The shared output gives the final term list together with the
one additional initial term in the exact term encoding. -/
theorem output_matches {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    outputBits (circuitInput wires) = ClockTermCode.encode (.clockInit :: ClockTermCode.final wires) := by
  unfold outputBits circuitInput
  simp only [List.length_ofFn, propagation_compiler_matches_clock_code,
    penalty_inputs_match_clock_code n L, penalty_edges_match_clock_code n L]
  simp only [ClockTermCode.final, ClockTermCode.encode, List.flatMap_cons, List.flatMap_append]
  rfl

/-- The initial list uses the extra initial term and the penalty
suffix of the final list. -/
theorem initial_suffix {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    ClockTermCode.initial n L = .clockInit :: (ClockTermCode.final wires).drop L := by
  let propagation := (List.finRange L).map (fun l => ClockTermCode.propagation l (wires l).1 (wires l).2)
  let penalties : List (ClockTermCode n L) :=
    (List.finRange n).map .input ++ (List.finRange (L - 1)).map .clockPenalty
  have h : propagation.length = L := by simp [propagation]
  have hdrop : (propagation ++ penalties).drop L = penalties := List.drop_left' h
  simpa only [ClockTermCode.initial, ClockTermCode.final, List.cons_append, List.append_assoc,
    propagation, penalties] using
    congrArg (List.cons ClockTermCode.clockInit) hdrop.symm

/-- The shared bit stream decodes without a remainder to the initial tag
and the complete final term list. -/
theorem output_decodes {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    ClockTermCode.read n L (L + n + (L - 1) + 1) (outputBits (circuitInput wires)) =
      some (.clockInit :: ClockTermCode.final wires, []) := by
  rw [output_matches]
  simpa only [List.length_cons, ClockTermCode.final_length, List.append_nil] using
    ClockTermCode.read_encode_roundtrip (.clockInit :: ClockTermCode.final wires) []

/-- The normalized input size is quadratic in a description length
that bounds the gate count, when all described wires are active. -/
theorem circuit_size_le {n L p : ℕ} (wires : Fin L → Fin n × Fin n)
    (hActive : n ≤ 2 * L) (hp : L ≤ p) :
    (inputBits (circuitInput wires)).length ≤ 4 * p ^ 2 + 3 * p + 2 := by
  have hwire := active_circuit_wire_bits_le wires hActive hp
  simp only [inputBits, circuitInput, List.length_append, unary_length, List.length_ofFn]
  omega

/-- The compiler's native transitions are bounded by a fourth-degree
polynomial in any description length bounding the number of gates,
once the normalized input is available. -/
theorem circuit_steps_le {n L p : ℕ} (wires : Fin L → Fin n × Fin n)
    (hActive : n ≤ 2 * L) (hp : L ≤ p) :
    totalSteps (circuitInput wires) ≤ 100 * (4 * p ^ 2 + 3 * p + 3) ^ 2 := by
  refine (steps_le (circuitInput wires)).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left ?_ 2))
  have h := circuit_size_le wires hActive hp
  omega

end Qatlib.Papers.AdiabEquiv04.MainResults.EndpointMachine
