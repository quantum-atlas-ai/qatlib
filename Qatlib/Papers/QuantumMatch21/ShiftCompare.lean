/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cyclic shift, comparison and position readout

We formalize the register actions in [NiroulaNam2021], equations (6)–(9) and (11)–(12)
([DOI](https://doi.org/10.1038/s41534-021-00369-3)).
The bit-register model distinguishes cyclic offsets from ordinary substring starts.
A marked cyclic position gives a substring match when its full window stays inside the text.
The circuit actions are expressed on basis labels. Gate counts take the cited controlled
permutation and marking decompositions as inputs, and the amplification schedule is external.
-/

namespace Qatlib.Papers.QuantumMatch21

/-- A computational-basis label for a register of binary text or pattern data. -/
abbrev Register (n : ℕ) := Fin n → Bool

/-- A left circular rotation by the prescribed number of positions. -/
def rotate {n : ℕ} (k : ℕ) (text : Register n) : Register n :=
  fun i => text ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- A zero rotation preserves every text bit. -/
theorem rotate_zero {n : ℕ} (text : Register n) : rotate 0 text = text := by
  funext i
  apply congrArg text
  apply Fin.ext
  change (i.val + 0) % n = i.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

/-- A rotation by the full register length is the identity. -/
theorem rotate_length {n : ℕ} (text : Register n) : rotate n text = text := by
  funext i
  apply congrArg text
  apply Fin.ext
  change (i.val + n) % n = i.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The composition of two circular rotations adds their offsets. -/
theorem rotate_add {n : ℕ} (a b : ℕ) (text : Register n) :
    rotate b (rotate a text) = rotate (a + b) text := by
  funext i
  apply congrArg text
  apply Fin.ext
  change ((i.val + b) % n + a) % n = (i.val + (a + b)) % n
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- The offset-controlled rotation is a permutation of text basis labels. -/
def rotationPerm {n : ℕ} (k : Fin n) : Register n ≃ Register n where
  toFun := rotate k.val
  invFun := rotate (n - k.val)
  left_inv text := by
    rw [rotate_add, show k.val + (n - k.val) = n by have := k.isLt; omega, rotate_length]
  right_inv text := by
    rw [rotate_add, show n - k.val + k.val = n by have := k.isLt; omega, rotate_length]

/-- The weighted value of the least-significant-bit-first shift controls. -/
def shiftValue (weight : ℕ) : List Bool → ℕ
  | [] => 0
  | bit :: bits => (if bit then weight else 0) + shiftValue (2 * weight) bits

/-- Execute the successive controlled rotations, doubling the shift size at each stage. -/
def controlledShifts {n : ℕ} (weight : ℕ) : List Bool → Register n → Register n
  | [], text => text
  | bit :: bits, text =>
    controlledShifts (2 * weight) bits (if bit then rotate weight text else text)

/-- The staged binary controls implement exactly the rotation by their decoded value. -/
theorem controlled_shifts_eq {n : ℕ} (weight : ℕ) (bits : List Bool) (text : Register n) :
    controlledShifts weight bits text = rotate (shiftValue weight bits) text := by
  induction bits generalizing weight text with
  | nil => simp [controlledShifts, shiftValue, rotate_zero]
  | cons bit bits ih =>
    cases bit <;> simp [controlledShifts, shiftValue, ih, rotate_add]

/-- A parallel layer of CNOTs XORs the mask into the pattern register. -/
def xorMask {m : ℕ} (mask pattern : Register m) : Register m :=
  fun i => (pattern i ^^ mask i)

/-- Applying the same comparison mask twice restores the pattern register. -/
theorem xor_mask_involutive {m : ℕ} (mask : Register m) :
    Function.Involutive (xorMask mask) := by
  intro pattern
  funext i
  cases hm : mask i <;> cases hp : pattern i <;> simp [xorMask, hm, hp]

/-- A zero comparison register is equivalent to agreement at every bit. -/
theorem xor_all_zero_iff {m : ℕ} (mask pattern : Register m) :
    (∀ i, xorMask mask pattern i = false) ↔ ∀ i, mask i = pattern i := by
  constructor
  · intro h i
    have hi := h i
    cases hm : mask i <;> cases hp : pattern i <;> simp_all [xorMask]
  · intro h i
    cases hb : pattern i <;> simp [xorMask, h i, hb]

/-- The registers after the shift and XOR, retaining the index label. -/
def compareBasis {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) : Fin n × Register n × Register m :=
  (k, rotate k.val text, xorMask (fun i => rotate k.val text (Fin.castLE hlen i)) pattern)

/-- The pattern agrees with the first bits of the circularly shifted text. -/
def CyclicMatch {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) : Prop :=
  ∀ i, rotate k.val text (Fin.castLE hlen i) = pattern i

/-- The all-zero pattern register marks exactly the cyclic matches. -/
theorem compare_mark_iff {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) :
    (∀ i, (compareBasis hlen text pattern k).2.2 i = false) ↔ CyclicMatch hlen text pattern k :=
  xor_all_zero_iff _ _

/-- The exact-match phase flips the all-zero comparison register. -/
noncomputable def phaseSign {m : ℕ} (comparison : Register m) : ℝ :=
  if ∀ i, comparison i = false then -1 else 1

/-- The negative phase labels exactly the cyclic matches. -/
theorem phase_marks_iff {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) :
    phaseSign (compareBasis hlen text pattern k).2.2 = -1 ↔ CyclicMatch hlen text pattern k := by
  rw [← compare_mark_iff hlen text pattern k]
  by_cases h : ∀ i, (compareBasis hlen text pattern k).2.2 i = false
  · rw [phaseSign, ite_eq_left h]
    exact iff_of_true rfl h
  · rw [phaseSign, ite_eq_right h]
    exact iff_of_false (by norm_num) h

/-- A substring match at a start with a full nonwrapping window. -/
def LinearMatch {n m : ℕ} (text : Register n) (pattern : Register m) (k : Fin n)
    (hwindow : k.val + m ≤ n) : Prop :=
  ∀ i : Fin m, text ⟨i.val + k.val, by have := i.isLt; omega⟩ = pattern i

/-- The cyclic and linear comparison tests agree at every nonwrapping start. -/
theorem cyclic_match_iff_linear {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) (hwindow : k.val + m ≤ n) :
    CyclicMatch hlen text pattern k ↔ LinearMatch text pattern k hwindow := by
  constructor <;> intro h i
  all_goals
    have hindex : i.val + k.val < n := by have := i.isLt; omega
    simpa only [rotate, Fin.val_castLE, Nat.mod_eq_of_lt hindex] using h i

/-- Reading the retained index on a marked nonwrapping basis state returns a
valid substring position. -/
theorem readout_of_marked_window {n m : ℕ} (hlen : m ≤ n) (text : Register n)
    (pattern : Register m) (k : Fin n) (hwindow : k.val + m ≤ n)
    (hmarked : ∀ i, (compareBasis hlen text pattern k).2.2 i = false) :
    (compareBasis hlen text pattern k).1 = k ∧ LinearMatch text pattern k hwindow :=
  ⟨rfl, (cyclic_match_iff_linear hlen text pattern k hwindow).mp
    ((compare_mark_iff hlen text pattern k).mp hmarked)⟩

/-- The logical wire budget, reserving separate clean workspaces for fan-out and marking. -/
def logicalWires (n m indexBits markingAncillas : ℕ) : ℕ :=
  n + m + indexBits + n / 2 + markingAncillas

/-- The wire budget is linear in the input lengths under the stated auxiliary bounds. -/
theorem logical_wires_le (n m indexBits markingAncillas : ℕ)
    (hindex : indexBits ≤ n) (hanc : markingAncillas ≤ m) :
    logicalWires n m indexBits markingAncillas ≤ 3 * n + 2 * m := by
  unfold logicalWires
  omega

/-- The two fan-out passes and the Fredkin decomposition give the paper's
per-register CNOT bound for the controlled rotation stages. -/
theorem rotation_cnot_count (n indexBits : ℕ) (hn : 2 ≤ n) :
    indexBits * ((n - 2) + 7 * (n - 1)) = (8 * n - 9) * indexBits := by
  rw [show (n - 2) + 7 * (n - 1) = 8 * n - 9 by omega, Nat.mul_comm]

/-- The counted CNOT and T budgets include forward and inverse uses for each round.
The arithmetic assumes the paper's gate estimates for each block. -/
def gateBudget (n m indexBits rounds : ℕ) : ℕ × ℕ :=
  ((indexBits * ((n - 2) + 7 * (n - 1)) + m + (6 * m - 12)) * (2 * rounds),
    ((8 * m - 17) + 7 * (n - 1) * indexBits) * (2 * rounds))

/-- With the gate estimates in their domain, the two budgets match equation (12),
with the amplification round count supplied as an integer. -/
theorem gate_budget_eq (n m indexBits rounds : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) :
    gateBudget n m indexBits rounds =
      (((7 * m - 12) + (8 * n - 9) * indexBits) * (2 * rounds),
        ((8 * m - 17) + 7 * (n - 1) * indexBits) * (2 * rounds)) := by
  apply Prod.ext
  · change (indexBits * ((n - 2) + 7 * (n - 1)) + m + (6 * m - 12)) * (2 * rounds) = _
    rw [rotation_cnot_count n indexBits hn, Nat.add_assoc,
      show m + (6 * m - 12) = 7 * m - 12 by omega, Nat.add_comm ((8 * n - 9) * indexBits)]
  · rfl

/-- Combining a per-round depth bound with the supplied square-root amplification budget
gives the serial depth bound, with the circuit constants kept explicit. -/
theorem depth_budget_le (n rounds oneRound logN logM ampFactor depthFactor : ℝ)
    (hround : 0 ≤ oneRound) (hamp : 0 ≤ ampFactor)
    (hamplify : rounds ≤ ampFactor * Real.sqrt n)
    (hdepth : oneRound ≤ depthFactor * (logN ^ 2 + logM + 1)) :
    rounds * oneRound ≤ ampFactor * depthFactor * (Real.sqrt n * (logN ^ 2 + logM + 1)) := by
  calc
    _ ≤ (ampFactor * Real.sqrt n) * (depthFactor * (logN ^ 2 + logM + 1)) :=
      mul_le_mul hamplify hdepth hround (mul_nonneg hamp (Real.sqrt_nonneg n))
    _ = _ := by ring

end Qatlib.Papers.QuantumMatch21
