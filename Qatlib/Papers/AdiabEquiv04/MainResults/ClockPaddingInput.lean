/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockFramed

@[expose] public section

/-!
# The identity padding used by the uniform endpoint compiler

In [AharonovEtAl2007Adiabatic], Lemma 3.10, a reciprocal-accuracy
budget q gives the exact integral padded length 2 * L * q.
The padding repeats the first gate's two wire addresses and marks
those gates with the identity label. The compiler then normalizes
the padded wire list.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- For requested error 1 / q, the source padding length is integral. -/
def paddedLength {g : ℕ} (c : SourceCircuit g) (q : ℕ) : ℕ := 2 * c.length * q

/-- Every original gate belongs to the padded circuit. -/
theorem length_le_padded {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) :
    c.length ≤ c.paddedLength q := by
  have h := Nat.mul_le_mul_left (2 * c.length) hq
  simp only [Nat.mul_one] at h
  unfold paddedLength
  omega

/-- After the original prefix the identity uses the first gate's actual pair of wires. -/
noncomputable def paddingGates {g : ℕ} (c : SourceCircuit g) : GateSeq c.width :=
  padGates (fun t => if t < c.length then c.gates t else c.gates 0) c.length

/-- The original gate prefix is unchanged. -/
theorem padding_gate_before {g : ℕ} (c : SourceCircuit g) {t : ℕ} (h : t < c.length) :
    c.paddingGates t = c.gates t := by
  simp [paddingGates, padGates, h]

/-- The padded gates all have the first gate's wire pair and identity matrix. -/
theorem padding_gate_after {g : ℕ} (c : SourceCircuit g) {t : ℕ} (h : c.length ≤ t) :
    (c.paddingGates t).i = (c.gates 0).i ∧ (c.paddingGates t).j = (c.gates 0).j ∧
      (c.paddingGates t).W = 1 := by
  simp [paddingGates, padGates, not_lt.mpr h]

/-- The gate-label list is transported to the padded circuit by one
fixed identity label, preserving the original prefix. -/
def paddingLabels {g : ℕ} (c : SourceCircuit g) (q : ℕ) (identity : Fin g) :
    Fin (c.paddedLength q) → Fin g :=
  fun t => if h : t.val < c.length then c.labels ⟨t.val, h⟩ else identity

/-- The actual finite-gate input to the existing endpoint compiler. -/
noncomputable def padded {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    SourceCircuit g where
  width := c.width
  length := c.paddedLength q
  two_le := c.two_le.trans (c.length_le_padded q hq)
  gates := c.paddingGates
  labels := c.paddingLabels q identity

/-- The binary key of an identity pad on the first gate's wires. -/
def firstPair {g : ℕ} (c : SourceCircuit g) : WirePair :=
  ((c.gates 0).i.val.bits, (c.gates 0).j.val.bits)

/-- The padded input contains exactly the original binary wire fields
followed by the indicated number of copies of the first pair. -/
theorem padded_keys {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    (c.padded q hq identity).keys =
      c.keys ++ List.replicate (c.paddedLength q - c.length) c.firstPair := by
  have hl := c.length_le_padded q hq
  apply List.ext_getElem
  · simp only [keys, padded, gateKeys, List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    simp only [keys, padded, gateKeys, List.getElem_ofFn]
    by_cases h : i < c.length
    · rw [List.getElem_append_left (by simpa [keys, gateKeys] using h)]
      simp [c.padding_gate_before h]
    · rw [List.getElem_append_right (by simpa [keys, gateKeys] using Nat.le_of_not_gt h)]
      have hi' := c.padding_gate_after (Nat.le_of_not_gt h)
      simp [firstPair, hi'.1, hi'.2.1]

/-- The padded list preserves every source tag and appends precisely one identity label per pad. -/
theorem padded_tags {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    (c.padded q hq identity).tags =
      c.tags ++ List.replicate (c.paddedLength q - c.length) identity := by
  have hl := c.length_le_padded q hq
  apply List.ext_getElem
  · simp only [tags, padded, List.length_map, List.length_finRange, List.length_append,
      List.length_replicate]
    omega
  · intro i hi hj
    by_cases h : i < c.length
    · rw [List.getElem_append_left (by simpa [tags] using h)]
      simp [tags, padded, paddingLabels, h]
    · rw [List.getElem_append_right (by simpa [tags] using Nat.le_of_not_gt h)]
      simp [tags, padded, paddingLabels, h]

/-- Encoding disjoint consecutive gate lists concatenates their wire words. -/
private theorem input_code_append (xs ys : List WirePair) :
    inputCode (xs ++ ys) = inputCode xs ++ inputCode ys := by
  simp [inputCode, fields, List.flatMap_append]

/-- Repeating an identity wire pair repeats its exact binary code length. -/
private theorem input_code_repeat (k : ℕ) (pair : WirePair) :
    (inputCode (List.replicate k pair)).length = k * (inputCode [pair]).length := by
  induction k with
  | zero => simp [inputCode, fields]
  | succ k ih =>
    rw [List.replicate_succ, show pair :: List.replicate k pair =
      [pair] ++ List.replicate k pair from rfl, input_code_append, List.length_append, ih]
    rw [Nat.succ_mul, Nat.add_comm]

/-- One copied pair can be charged to the original input, where it occurs. -/
private theorem first_pair_size {g : ℕ} (c : SourceCircuit g) :
    (inputCode [c.firstPair]).length ≤ (inputCode c.keys).length := by
  have hmem : c.firstPair ∈ c.keys := by
    unfold keys gateKeys firstPair
    exact List.mem_ofFn.mpr ⟨⟨0, by have := c.two_le; omega⟩, rfl⟩
  obtain ⟨xs, ys, h⟩ := List.append_of_mem hmem
  rw [h, input_code_append, show c.firstPair :: ys = [c.firstPair] ++ ys from rfl, input_code_append]
  simp only [List.length_append]
  omega

/-- The compiler input length grows at most linearly in the padding
length and the original encoded input size. -/
theorem padded_input_size {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    (c.padded q hq identity).input.length ≤ (c.paddedLength q + 1) * (c.input.length + 1) := by
  let k := c.paddedLength q - c.length
  have hc : List.length (c.padded q hq identity).input =
      c.input.length + k * ((inputCode [c.firstPair]).length + 1) := by
    simp only [input, inputWord, c.padded_keys q hq identity, c.padded_tags q hq identity,
      input_code_append, List.length_append, List.length_map, List.length_replicate, input_code_repeat,
      k, Nat.mul_add, Nat.mul_one]
    omega
  have hp : (inputCode [c.firstPair]).length ≤ c.input.length :=
    c.first_pair_size.trans (by simp [input, inputWord])
  rw [hc]
  calc
    _ ≤ c.input.length + c.paddedLength q * (c.input.length + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add_right hp _)) _
    _ ≤ _ := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- The input transport works only on finite binary keys and labels.
It does not inspect matrices or require a representation of a real error. -/
def paddedInputWord {g : ℕ} (keys : List WirePair) (tags : List (Fin g)) (q : ℕ)
    (identity : Fin g) : List (Symbol g) :=
  let pads := 2 * keys.length * q - keys.length
  inputWord (keys ++ List.replicate pads (keys.headD ([], [])))
    (tags ++ List.replicate pads identity)

/-- The executable data preparation is exactly the compiler input for the padded circuit. -/
theorem padded_input_word {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    paddedInputWord c.keys c.tags q identity = (c.padded q hq identity).input := by
  have hl : c.keys.length = c.length := by simp [keys, gateKeys]
  have h0 : 0 < c.length := by have := c.two_le; omega
  have hp : c.keys.headD ([], []) = c.firstPair := by
    simp [List.head?_eq_getElem?, keys, gateKeys, h0, firstPair]
  simp only [paddedInputWord, input, c.padded_keys q hq identity, c.padded_tags q hq identity,
    hl, hp, paddedLength]

/-- The actual native compiler starts on the exact padded input and
halts with the complete frame at a polynomial bound in the padded
gate count and the original binary input length. -/
theorem padded_compile {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let pc := c.padded q hq identity
    At (time pc.keys pc.tags pc.stencils)
      (Turing.initList (machine g) (paddedInputWord c.keys c.tags q identity))
      (Turing.haltList (machine g) pc.output) ∧
    time pc.keys pc.tags pc.stencils ≤
      1040000 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 := by
  intro pc
  rw [c.padded_input_word q hq identity]
  refine ⟨pc.compile, pc.compile_time_le.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (c.padded_input_size q hq identity) _) _)

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
