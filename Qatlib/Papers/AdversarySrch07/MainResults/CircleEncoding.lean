/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.Definitions

@[expose] public section

/-!
# The ordinary and cyclic ordered-search inputs

[ChildsLee2008], Section 3 ([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)),
first extends the threshold input by appending its complement.
To recover an ordinary input from a cyclic input, the paper reads the last bit of the first
half and uses the half ending in one. The marked position and this orientation bit together
identify the cyclic input. The results here give the bit and output-label identities for
these operations.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdversarySrch07.MainResults

open Qatlib.Papers.AdversarySrch07.MainResults (ospInput)

/-- The ordinary ordered-search query gives one exactly at or after the marked position. -/
def thresholdBit {n : ℕ} (w j : Fin n) : Bool :=
  decide (w.val ≤ j.val)

/-- The Boolean value of the Public cyclic ordered-search input at an address. -/
def circleBit {n : ℕ} (x a : Fin (2 * n)) : Bool :=
  decide (ospInput n x a = 1)

/-- The copy of an ordinary address in the first half of the cyclic input. -/
def firstHalf {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨j.val, by have := j.isLt; omega⟩

/-- The copy of an ordinary address in the second half of the cyclic input. -/
def secondHalf {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨j.val + n, by have := j.isLt; omega⟩

/-- The ordinary address underlying a cyclic address in either half. -/
def halfAddress {n : ℕ} (a : Fin (2 * n)) : Fin n :=
  if h : a.val < n then ⟨a.val, h⟩
  else ⟨a.val - n, by have := a.isLt; omega⟩

/-- Whether a cyclic address lies in the second half. -/
def isSecondHalf {n : ℕ} (a : Fin (2 * n)) : Bool :=
  decide (n ≤ a.val)

/-- The final address of the first half, namely the paper's `n`th bit. -/
def orientationAddress {n : ℕ} (hn : 0 < n) : Fin (2 * n) :=
  firstHalf ⟨n - 1, by omega⟩

/-- The bit read at the paper's orientation address. -/
def circleOrientation {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) : Bool :=
  circleBit x (orientationAddress hn)

/-- The position and chosen half specify the Public cyclic input label. The positive
orientation places the threshold in the first half, and the other orientation swaps the halves. -/
def encodeCircleLabel {n : ℕ} (w : Fin n) (positive : Bool) : Fin (2 * n) :=
  if positive then
    if h : w.val = 0 then ⟨0, by have := w.isLt; omega⟩
    else ⟨2 * n - w.val, by have := w.isLt; omega⟩
  else ⟨n - w.val, by have := w.isLt; omega⟩

/-- The ordinary marked position of the cyclic input, read from the half ending in one. -/
def circleMark {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) : Fin n :=
  if hzero : x.val = 0 then ⟨0, hn⟩
  else if hmid : x.val ≤ n then ⟨n - x.val, by omega⟩
  else ⟨2 * n - x.val, by have := x.isLt; omega⟩

/-- Decode the full cyclic output label as the ordinary label and the orientation bit. -/
def decodeCircleLabel {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) : Fin n × Bool :=
  (circleMark hn x, circleOrientation hn x)

/-- The cyclic Boolean input uses the same modular test as the Public alphabet-valued input. -/
theorem circle_bit_eq_decide {n : ℕ} (x a : Fin (2 * n)) :
    circleBit x a = decide ((x.val + a.val) % (2 * n) < n) := by
  unfold circleBit ospInput
  split <;> simp_all

/-- The first half projects to its original address. -/
theorem half_address_first {n : ℕ} (j : Fin n) :
    halfAddress (firstHalf j) = j := by
  simp [halfAddress, firstHalf, j.isLt]

/-- The second half projects to its original address. -/
theorem half_address_second {n : ℕ} (j : Fin n) :
    halfAddress (secondHalf j) = j := by
  have h : ¬j.val + n < n := by omega
  apply Fin.ext
  simp [halfAddress, secondHalf, h]

/-- First-half addresses have a zero half bit. -/
theorem is_second_half_first {n : ℕ} (j : Fin n) :
    isSecondHalf (firstHalf j) = false := by
  simp [isSecondHalf, firstHalf, Nat.not_le_of_lt j.isLt]

/-- Second-half addresses have a one half bit. -/
theorem is_second_half_second {n : ℕ} (j : Fin n) :
    isSecondHalf (secondHalf j) = true := by
  simp [isSecondHalf, secondHalf]

/-- Each cyclic address is the copy of its underlying address in the indicated half. -/
theorem circle_address_rebuild {n : ℕ} (a : Fin (2 * n)) :
    (if isSecondHalf a then secondHalf (halfAddress a) else firstHalf (halfAddress a)) = a := by
  by_cases h : a.val < n
  · have hn : ¬n ≤ a.val := by omega
    apply Fin.ext
    simp [halfAddress, isSecondHalf, firstHalf, h, hn]
  · have hn : n ≤ a.val := by omega
    apply Fin.ext
    simp [halfAddress, isSecondHalf, secondHalf, h, hn]

/-- Splitting a cyclic query address into its ordinary address and half bit gives an equivalence. -/
def circleAddressEquiv {n : ℕ} : (Fin n × Bool) ≃ Fin (2 * n) where
  toFun p := if p.2 then secondHalf p.1 else firstHalf p.1
  invFun a := (halfAddress a, isSecondHalf a)
  left_inv := by
    rintro ⟨j, half⟩
    cases half <;>
      simp [half_address_first, half_address_second, is_second_half_first, is_second_half_second]
  right_inv := circle_address_rebuild

/-- One period can be removed from an address sum within two periods. -/
private theorem mod_sub_period {s n : ℕ} (hl : 2 * n ≤ s) (hu : s < 4 * n) :
    s % (2 * n) = s - 2 * n := by
  rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega : s - 2 * n < 2 * n)]

/-- Corresponding addresses in opposite halves have complementary cyclic input bits.
This holds for every cyclic label, including rotations with a split run of ones. -/
theorem circle_second_half {n : ℕ} (x : Fin (2 * n)) (j : Fin n) :
    circleBit x (secondHalf j) = !(circleBit x (firstHalf j)) := by
  have hx := x.isLt
  have hj := j.isLt
  simp only [circle_bit_eq_decide, secondHalf, firstHalf, ← Nat.add_assoc]
  set s := x.val + j.val
  by_cases hlow : s < n
  · rw [Nat.mod_eq_of_lt (by omega : s + n < 2 * n),
      Nat.mod_eq_of_lt (by omega : s < 2 * n)]
    have hnot : ¬s + n < n := by omega
    simp [hnot, hlow]
  by_cases hmid : s < 2 * n
  · rw [mod_sub_period (by omega : 2 * n ≤ s + n) (by omega),
      Nat.mod_eq_of_lt hmid]
    have hyes : s + n - 2 * n < n := by omega
    simp [hyes, hlow]
  · rw [mod_sub_period (by omega : 2 * n ≤ s + n) (by omega),
      mod_sub_period (by omega : 2 * n ≤ s) (by omega)]
    have hnot : ¬s + n - 2 * n < n := by omega
    have hyes : s - 2 * n < n := by omega
    simp [hnot, hyes]

/-- For an encoded label, the first-half query is the threshold bit with the orientation
correction. -/
theorem circle_first_half_encoded {n : ℕ} (w : Fin n) (positive : Bool) (j : Fin n) :
    circleBit (encodeCircleLabel w positive) (firstHalf j) =
      Bool.xor (thresholdBit w j) (!positive) := by
  have hw := w.isLt
  have hj := j.isLt
  rw [circle_bit_eq_decide]
  cases positive with
  | false =>
      simp only [encodeCircleLabel, Bool.false_eq_true, ↓reduceIte, firstHalf, thresholdBit]
      rw [Nat.mod_eq_of_lt (by omega : n - w.val + j.val < 2 * n)]
      by_cases h : w.val ≤ j.val
      · have hh : ¬n - w.val + j.val < n := by omega
        simp [hh, h]
      · have hh : n - w.val + j.val < n := by omega
        simp [hh, h]
  | true =>
      by_cases hzero : w.val = 0
      · simp only [encodeCircleLabel, ↓reduceIte, dite_eq_left hzero, firstHalf, thresholdBit,
          Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : j.val < 2 * n)]
        have hwj : w.val ≤ j.val := by omega
        simp only [decide_eq_true hj, decide_eq_true hwj]
        rfl
      · simp only [encodeCircleLabel, ↓reduceIte, dite_eq_right hzero, firstHalf, thresholdBit]
        by_cases h : w.val ≤ j.val
        · rw [mod_sub_period (by omega : 2 * n ≤ 2 * n - w.val + j.val) (by omega)]
          have hh : 2 * n - w.val + j.val - 2 * n < n := by omega
          simp [hh, h]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * n - w.val + j.val < 2 * n)]
          have hh : ¬2 * n - w.val + j.val < n := by omega
          simp [hh, h]

/-- The paper's orientation query recovers the orientation used to encode a cyclic label. -/
theorem circle_orientation_encoded {n : ℕ} (hn : 0 < n) (w : Fin n) (positive : Bool) :
    circleOrientation hn (encodeCircleLabel w positive) = positive := by
  have hw := w.isLt
  have h : w.val ≤ n - 1 := by omega
  unfold circleOrientation orientationAddress
  rw [circle_first_half_encoded]
  cases positive <;> simp [thresholdBit, h]

/-- A cyclic label produced from a marked position decodes to that same position. -/
theorem circle_mark_encoded {n : ℕ} (hn : 0 < n) (w : Fin n) (positive : Bool) :
    circleMark hn (encodeCircleLabel w positive) = w := by
  have hw := w.isLt
  apply Fin.ext
  cases positive with
  | false =>
      have hz : ¬n - w.val = 0 := by omega
      have hm : n - w.val ≤ n := by omega
      simp [circleMark, encodeCircleLabel, hz, hm]
      omega
  | true =>
      by_cases h : w.val = 0
      · simp [circleMark, encodeCircleLabel, h]
      · have hz : ¬2 * n - w.val = 0 := by omega
        have hm : ¬2 * n - w.val ≤ n := by omega
        simp [circleMark, encodeCircleLabel, h, hz, hm]
        omega

/-- Decoding an encoded label recovers both the ordinary label and the orientation. -/
theorem decode_encode_circle {n : ℕ} (hn : 0 < n) (w : Fin n) (positive : Bool) :
    decodeCircleLabel hn (encodeCircleLabel w positive) = (w, positive) :=
  Prod.ext (circle_mark_encoded hn w positive) (circle_orientation_encoded hn w positive)

/-- Every cyclic label can be represented by an ordinary marked position and an orientation. -/
private theorem encode_circle_label_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun p : Fin n × Bool => encodeCircleLabel p.1 p.2) := by
  intro x
  have hx := x.isLt
  by_cases hz : x.val = 0
  · refine ⟨(⟨0, hn⟩, true), Fin.ext ?_⟩
    simp [encodeCircleLabel, hz]
  by_cases hm : x.val ≤ n
  · refine ⟨(⟨n - x.val, by omega⟩, false), Fin.ext ?_⟩
    simp [encodeCircleLabel]
    omega
  · have hw : ¬2 * n - x.val = 0 := by omega
    refine ⟨(⟨2 * n - x.val, by omega⟩, true), Fin.ext ?_⟩
    simp [encodeCircleLabel, hw]
    omega

/-- The ordinary answer and a remembered orientation reconstruct the full cyclic output label. -/
theorem encode_decode_orientation {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) :
    encodeCircleLabel (decodeCircleLabel hn x).1 (circleOrientation hn x) = x := by
  obtain ⟨⟨w, positive⟩, rfl⟩ := encode_circle_label_surjective hn x
  rw [decode_encode_circle, circle_orientation_encoded]

/-- Full cyclic labels are equivalent to ordinary marked positions paired with their orientation. -/
def circleLabelEquiv {n : ℕ} (hn : 0 < n) : (Fin n × Bool) ≃ Fin (2 * n) where
  toFun p := encodeCircleLabel p.1 p.2
  invFun := decodeCircleLabel hn
  left_inv p := decode_encode_circle hn p.1 p.2
  right_inv := encode_decode_orientation hn

/-- At either copy of an ordinary address, the answer applies the orientation and half
corrections to the threshold bit. -/
theorem circle_bit_encoded_address {n : ℕ} (w : Fin n) (positive half : Bool) (j : Fin n) :
    circleBit (encodeCircleLabel w positive) (if half then secondHalf j else firstHalf j) =
      Bool.xor (Bool.xor (thresholdBit w j) (!positive)) half := by
  cases half
  · simp only [Bool.false_eq_true, ↓reduceIte, circle_first_half_encoded]
    cases positive <;> cases thresholdBit w j <;> rfl
  · simp only [↓reduceIte, circle_second_half, circle_first_half_encoded]
    cases positive <;> cases thresholdBit w j <;> rfl

/-- At every cyclic address, the ordinary threshold together with the orientation and half
bits determines the cyclic answer. -/
theorem circle_bit_eq_threshold {n : ℕ} (hn : 0 < n) (x a : Fin (2 * n)) :
    circleBit x a =
      Bool.xor (thresholdBit (decodeCircleLabel hn x).1 (halfAddress a))
        (Bool.xor (!(circleOrientation hn x)) (isSecondHalf a)) := by
  obtain ⟨⟨w, positive⟩, rfl⟩ := encode_circle_label_surjective hn x
  rw [decode_encode_circle, circle_orientation_encoded]
  conv_lhs => rw [← circle_address_rebuild a]
  rw [circle_bit_encoded_address]
  cases positive <;> cases isSecondHalf a <;> cases thresholdBit w (halfAddress a) <;> rfl

/-- For an arbitrary cyclic input, querying the half identified by the orientation bit
gives the ordinary ordered-search answer at every ordinary address. -/
theorem threshold_bit_eq_circle {n : ℕ} (hn : 0 < n) (x : Fin (2 * n)) (j : Fin n) :
    thresholdBit (decodeCircleLabel hn x).1 j =
      circleBit x (if circleOrientation hn x then firstHalf j else secondHalf j) := by
  obtain ⟨⟨w, positive⟩, rfl⟩ := encode_circle_label_surjective hn x
  rw [decode_encode_circle, circle_orientation_encoded]
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte, circle_second_half, circle_first_half_encoded]
    cases thresholdBit w j <;> rfl
  · simp only [↓reduceIte, circle_first_half_encoded]
    cases thresholdBit w j <;> rfl

/-- With positive orientation, encircling an ordinary input uses the same bit on the first
half and its complement on the second half, for every cyclic address. -/
theorem circle_bit_of_threshold {n : ℕ} (hn : 0 < n) (w : Fin n) (a : Fin (2 * n)) :
    circleBit (encodeCircleLabel w true) a =
      Bool.xor (thresholdBit w (halfAddress a)) (isSecondHalf a) := by
  rw [circle_bit_eq_threshold hn, decode_encode_circle, circle_orientation_encoded]
  cases isSecondHalf a <;> rfl

end Qatlib.Papers.AdversarySrch07.MainResults
