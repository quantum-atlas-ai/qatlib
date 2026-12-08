/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingCount
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingInput
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPairPrefix

@[expose] public section

/-!
# Native work on the inputs of the padded endpoint compiler

The original word supplies the gate labels, the binary wires and the
padding seed. With a positive unary reciprocal budget, the finite tape
stages produce the exact tag and wire tails in Lemma 3.10 of
[AharonovEtAl2007Adiabatic].
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- The original gate labels in the native alphabet. -/
def tagWord {g : ℕ} (c : SourceCircuit g) : List (Symbol g) := c.tags.map tagSymbol

/-- The original wire keys in the native alphabet. -/
def wireWord {g : ℕ} (c : SourceCircuit g) : List (Symbol g) :=
  (inputCode c.keys).map RawCoeffCompiler.rawEncode

/-- Wire key encoding commutes with the native pair reader. -/
private theorem key_to_native {g : ℕ} (ks : List Bool) :
    ClockPairPrefix.key (RawCoeffCompiler.rawEncode (g := g)) ks =
      (keyCode ks).map RawCoeffCompiler.rawEncode := by
  induction ks with
  | nil => rfl
  | cons b bs ih => simp only [ClockPairPrefix.key, keyCode, List.map_cons, ih]

/-- The original wire word has the first gate's two encoded wire keys at its head. -/
private theorem keys_first {g : ℕ} (c : SourceCircuit g) : c.keys = c.firstPair :: c.keys.tail := by
  have h0 : 0 < c.length := by have := c.two_le; omega
  have hn : c.keys ≠ [] := by
    intro h
    have hl : c.keys.length = c.length := by simp [keys, gateKeys]
    rw [h] at hl
    exact (Nat.ne_of_gt h0) hl.symm
  rw [← List.cons_head_tail hn]
  simp [List.head_eq_getElem, keys, gateKeys, firstPair]

/-- The source's first two encoded wire keys are the seed used by every identity pad. -/
def pairWord {g : ℕ} (c : SourceCircuit g) : List (Symbol g) :=
  (inputCode [c.firstPair]).map RawCoeffCompiler.rawEncode

/-- The source word is split by its original label prefix in linear native time. -/
theorem split_source {g : ℕ} (c : SourceCircuit g) :
    ClockPrefix.At fallback isTag (2 * c.length + 2)
      (ClockPrefix.cfg (some false) c.input [] [])
      (ClockPrefix.cfg none c.wireWord [] c.tagWord) := by
  have hp : ∀ x ∈ c.tagWord, isTag x = true := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have hs : c.wireWord.head?.any isTag = false := by
    unfold wireWord
    cases inputCode c.keys <;> rfl
  have h := ClockPrefix.runs fallback isTag c.tagWord c.wireWord [] hp hs
  simpa only [tagWord, tags, List.append_nil, List.length_map,
    List.length_finRange, wireWord, input, inputWord] using h

/-- The first two keys can be extracted from the actual encoded wire tape in linear native time. -/
theorem read_seed {g : ℕ} (c : SourceCircuit g) :
    let rest := (inputCode c.keys.tail).map (RawCoeffCompiler.rawEncode (g := g))
    ClockPairPrefix.At fallback RawCoeffCompiler.rawDecode (2 * c.pairWord.length + 1)
      (ClockPairPrefix.cfg (some (some (true, false))) c.wireWord [] [])
      (ClockPairPrefix.cfg none rest [] c.pairWord) := by
  intro rest
  have he : c.pairWord =
      ClockPairPrefix.key RawCoeffCompiler.rawEncode c.firstPair.1 ++
      ClockPairPrefix.key RawCoeffCompiler.rawEncode c.firstPair.2 := by
    simp [pairWord, key_to_native, inputCode, fields]
  have hw : c.wireWord = c.pairWord ++ rest := by
    unfold wireWord pairWord
    conv_lhs => rw [c.keys_first]
    simp [rest, inputCode, fields, List.append_assoc]
  simpa only [← he, ← hw, List.append_nil] using
    ClockPairPrefix.runs fallback RawCoeffCompiler.rawDecode RawCoeffCompiler.rawEncode
      RawCoeffCompiler.raw_inverse c.firstPair.1 c.firstPair.2 rest []

/-- The repeat counter is the classical source gate count times the identity multiplicity. -/
theorem pad_tokens {g : ℕ} (c : SourceCircuit g) (q : ℕ) :
    ClockRepeat.At fallback (ClockPadCount.padCost c.length q)
      (ClockRepeat.cfg (some none) c.tagWord
        (List.replicate (2 * q - 1) fallback) [] [])
      (ClockRepeat.cfg none [] (List.replicate (2 * q - 1) fallback) []
        (List.replicate (c.paddedLength q - c.length) fallback)) := by
  simpa only [tagWord, tags, List.length_map, List.length_finRange, ClockPadCount.pads, paddedLength] using
    ClockPadCount.counts fallback c.tagWord q

/-- Serializing repeated first pairs agrees exactly with repeating their native word. -/
private theorem pair_repeat {g : ℕ} (c : SourceCircuit g) (k : ℕ) :
    (List.replicate k c.pairWord).flatten =
      (inputCode (List.replicate k c.firstPair)).map RawCoeffCompiler.rawEncode := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
    simp [pairWord, inputCode, fields, List.append_assoc]

/-- The actual repeated first-gate wire word is the full encoded padding wire tail. -/
theorem wire_tail {g : ℕ} (c : SourceCircuit g) (q : ℕ) :
    let count := c.paddedLength q - c.length
    ClockRepeat.At fallback (count * (2 * c.pairWord.length + 3) + 1)
      (ClockRepeat.cfg (some none) (List.replicate count fallback) c.pairWord [] [])
      (ClockRepeat.cfg none [] c.pairWord []
        ((inputCode (List.replicate count c.firstPair)).map RawCoeffCompiler.rawEncode)) := by
  simpa only [paddedLength, ClockPadCount.pads, pair_repeat] using
    ClockPadCount.suffix fallback c.length q c.pairWord

/-- Repeating the fixed gate-table identity tag produces one tag per pad. -/
theorem tag_tail {g : ℕ} (c : SourceCircuit g) (q : ℕ) (identity : Fin g) :
    let count := c.paddedLength q - c.length
    let symbol := tagSymbol identity
    ClockRepeat.At fallback (5 * count + 1)
      (ClockRepeat.cfg (some none) (List.replicate count fallback) [symbol] [] [])
      (ClockRepeat.cfg none [] [symbol] [] (List.replicate count symbol)) := by
  have hf (k : ℕ) : (List.replicate k [tagSymbol identity]).flatten =
      List.replicate k (tagSymbol identity) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih, List.singleton_append, List.replicate_succ]
  simpa only [paddedLength, ClockPadCount.pads, hf, List.length_cons, List.length_nil,
    show (2 : ℕ) * (0 + 1) + 3 = 5 from rfl, Nat.mul_comm] using
    ClockPadCount.suffix fallback c.length q [tagSymbol identity]

/-- The stage outputs form exactly the words read by the existing padded compiler. -/
theorem stage_word {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let count := c.paddedLength q - c.length
    c.tagWord ++ List.replicate count (tagSymbol identity) ++ c.wireWord ++
        (inputCode (List.replicate count c.firstPair)).map RawCoeffCompiler.rawEncode =
      (c.padded q hq identity).input := by
  simp [input, inputWord, tagWord, wireWord, c.padded_keys q hq identity,
    c.padded_tags q hq identity, inputCode, fields, List.flatMap_append, List.append_assoc]

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
