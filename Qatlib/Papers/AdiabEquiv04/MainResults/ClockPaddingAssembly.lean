/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingWork

@[expose] public section

/-!
# Assemble the padding word and bound its native preprocessing cost

Each constituent finite-tape process runs on the words specified by
the preceding stage. The three final moves concatenate the original
and padded sections in the endpoint compiler's reading order.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- Moving a complete tape prepends it in order using two steps per symbol plus two checks. -/
private theorem prepend {A : Type} (marker : A) (xs ys : List A) :
    ClockPrefix.At marker (fun _ => true) (2 * xs.length + 2)
      (ClockPrefix.cfg (some false) xs [] ys) (ClockPrefix.cfg none [] [] (xs ++ ys)) := by
  simpa only [List.append_nil] using
    ClockPrefix.runs marker (fun _ => true) xs [] ys (fun _ _ => rfl) rfl

/-- The original wire word can be retained while the reader consumes its copy. -/
theorem copy_wire {g : ℕ} (c : SourceCircuit g) :
    ClockCopy.At fallback (2 * c.wireWord.length + 2)
      (ClockCopy.cfg (some false) c.wireWord [] [])
      (ClockCopy.cfg none c.wireWord [] c.wireWord) := by
  simpa only [List.append_nil] using ClockCopy.runs fallback c.wireWord []

/-- Three native moves produce exactly the padded input word in the standard gate encoding. -/
theorem assemble {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let k := c.paddedLength q - c.length
    let addr := (inputCode (List.replicate k c.firstPair)).map RawCoeffCompiler.rawEncode
    let ids := List.replicate k (tagSymbol identity)
    let wires := c.wireWord ++ addr
    ClockPrefix.At fallback (fun _ => true) (2 * c.wireWord.length + 2)
      (ClockPrefix.cfg (some false) c.wireWord [] addr) (ClockPrefix.cfg none [] [] wires) ∧
    ClockPrefix.At fallback (fun _ => true) (2 * k + 2)
      (ClockPrefix.cfg (some false) ids [] wires) (ClockPrefix.cfg none [] [] (ids ++ wires)) ∧
    ClockPrefix.At fallback (fun _ => true) (2 * c.length + 2)
      (ClockPrefix.cfg (some false) c.tagWord [] (ids ++ wires))
      (ClockPrefix.cfg none [] [] (c.padded q hq identity).input) := by
  intro k addr ids wires
  refine ⟨prepend fallback c.wireWord addr, ?_, ?_⟩
  · simpa only [ids, List.length_replicate] using prepend fallback ids wires
  · have hw : c.tagWord ++ (ids ++ wires) = (c.padded q hq identity).input := by
      simpa only [wires, addr, ids, k, List.append_assoc] using c.stage_word q hq identity
    rw [← hw]
    simpa only [tagWord, tags, List.length_map, List.length_finRange] using
      prepend fallback c.tagWord (ids ++ wires)

/-- The sum of the certified preprocessing stage costs. -/
def padWork {g : ℕ} (c : SourceCircuit g) (q : ℕ) : ℕ :=
  let L := c.length
  let K := c.paddedLength q - L
  let W := c.wireWord.length
  let R := c.pairWord.length
  (2 * L + 2) + (2 * L + 2) + (2 * W + 2) + (2 * R + 1) +
  ClockPadCount.tickCost q + ClockPadCount.padCost L q + (2 * K + 2) +
  (K * (2 * R + 3) + 1) + (5 * K + 1) + (2 * W + 2) + (2 * K + 2) + (2 * L + 2)

/-- The complete sum is polynomial in the original binary input and the padded gate count. -/
theorem pad_work_le {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) :
    c.padWork q ≤ 60 * ((c.paddedLength q + 1) * (c.input.length + 1)) := by
  let M := c.paddedLength q
  let P := c.input.length
  let B := (M + 1) * (P + 1)
  let K := M - c.length
  have hL : c.length ≤ B := (c.length_le_padded q hq).trans
    ((Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos P)))
  have hK : K ≤ B := (Nat.sub_le M c.length).trans
    ((Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos P)))
  have hqM : q ≤ M := by
    unfold M paddedLength
    have h := c.two_le
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hqB : q ≤ B := hqM.trans
    ((Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos P)))
  have hwP : c.wireWord.length ≤ P := by
    simp [P, wireWord, input, inputWord]
  have hwB : c.wireWord.length ≤ B := hwP.trans
    ((Nat.le_succ P).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos M)))
  have hr : c.pairWord.length ≤ c.wireWord.length := by
    have hmem : c.firstPair ∈ c.keys := by
      unfold keys gateKeys firstPair
      exact List.mem_ofFn.mpr ⟨⟨0, by have := c.two_le; omega⟩, rfl⟩
    obtain ⟨xs, ys, he⟩ := List.append_of_mem hmem
    simp [wireWord, pairWord, he, inputCode, fields, List.flatMap_append]
    omega
  have hrB : c.pairWord.length ≤ B := hr.trans hwB
  have hkr : K * c.pairWord.length ≤ B :=
    Nat.mul_le_mul ((Nat.sub_le M c.length).trans (Nat.le_succ M))
      ((hr.trans hwP).trans (Nat.le_succ P))
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos P)
  let L := c.length
  let W := c.wireWord.length
  let R := c.pairWord.length
  have ht : K * (2 * R + 3) = 2 * (K * R) + 3 * K := by
    rw [Nat.mul_add K, ← Nat.mul_assoc K 2 R, Nat.mul_comm K 2, Nat.mul_assoc 2 K R,
      Nat.mul_comm K 3]
  change (2 * L + 2) + (2 * L + 2) + (2 * W + 2) + (2 * R + 1) +
    (7 * (q - 1) + 1) + (2 * K + 3 * L + 1) + (2 * K + 2) +
    (K * (2 * R + 3) + 1) + (5 * K + 1) + (2 * W + 2) + (2 * K + 2) + (2 * L + 2) ≤ 60 * B
  rw [ht]
  dsimp only [L, W, R]
  omega

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
