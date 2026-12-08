/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.Ring
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormPoly
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockEndpointPolytime

@[expose] public section

/-!
# Compatibility of the wire normalizer and endpoint compiler

The native output is the actual input alphabet of the existing
endpoint compiler, with the same field order and no recoding step.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

/-- Convert the rank-word expression into the endpoint compiler's
wire-pair representation. -/
private theorem payload_matches (table : List Key) (gates : List WirePair) :
    rankBits table gates = rawGateWireBits
      (gates.map fun g => ((scan g.1 table).1, (scan g.2 table).1)) := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    change (rankWord table g.1 ++ (rankWord table g.2 ++ rankBits table gates)) =
      ((gateWireWords ((scan g.1 table).1, (scan g.2 table).1)) ++ rawGateWireBits
        (gates.map fun g => ((scan g.1 table).1, (scan g.2 table).1)))
    rw [ih, gateWireWords, scan_rank, scan_rank, List.append_assoc]
    rfl

/-- The normalizer's native output is already the exact input
stream expected by the local endpoint compiler. -/
theorem output_matches (gates : List WirePair) :
    outputBits gates = EndpointMachine.inputBits (normalize gates) := by
  simp only [outputBits, EndpointMachine.inputBits, normalize_width, normalize_count]
  rw [payload_matches]
  rfl

/-- Bound the normalized bit stream, including both headers. -/
theorem output_size_le (gates : List WirePair) :
    (outputBits gates).length ≤ (inputCode gates).length ^ 2 + 2 * (inputCode gates).length + 2 := by
  let p := (inputCode gates).length
  have hcount : 2 * gates.length ≤ p := by
    rw [← field_length]
    exact field_count_le (fields gates)
  have hpay := payload_le gates
  simp only [outputBits, unary, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- The sum of the two native stage counts is polynomial in the raw
binary input. This includes the entire normalization and the entire
endpoint-compiler run at their common exact bit interface. -/
theorem staged_time_le (gates : List WirePair) :
    totalTime gates + EndpointMachine.totalSteps (normalize gates) ≤
      1000 * ((inputCode gates).length + 1) ^ 4 := by
  let p := (inputCode gates).length
  let q := p + 1
  have hnorm : totalTime gates ≤ 32 * q ^ 2 := total_time_le gates
  have hsize : (outputBits gates).length + 1 ≤ 3 * q ^ 2 := by
    have h := output_size_le gates
    change (outputBits gates).length ≤ p ^ 2 + 2 * p + 2 at h
    dsimp [q]
    nlinarith only [h, Nat.zero_le p]
  have hcompiler : EndpointMachine.totalSteps (normalize gates) ≤
      100 * ((outputBits gates).length + 1) ^ 2 := by
    rw [output_matches]
    exact EndpointMachine.steps_le _
  have hc : EndpointMachine.totalSteps (normalize gates) ≤ 900 * q ^ 4 := by
    refine hcompiler.trans ?_
    calc
      _ ≤ 100 * (3 * q ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      _ = 900 * q ^ 4 := by ring
  have hq : 1 ≤ q := by
    dsimp [q]
    omega
  have hsq : q ^ 2 ≤ q ^ 4 := by
    calc
      _ = q ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)
      _ = q ^ 4 := by ring
  change totalTime gates + EndpointMachine.totalSteps (normalize gates) ≤ 1000 * q ^ 4
  omega

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
