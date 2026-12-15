/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DihedralHSP04.MainResults.CombinationCorrectness
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.RecordExtract.DihedralSummandExtraction

/-!
# Modular subset-sum measurement in the dihedral sieve

[DihedralHSP04], Section 3. An additive query writes the low-bit sum of the
selected labels into a fresh register. Conditioning on two computed masks in
one fibre gives a phase qubit whose label is the difference of their full
sums. Sections 2.2 and 3 use the same cyclic Fourier record and Hadamard
readout as the public dihedral phase-qubit model.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.DihedralHSP04.MaskInterference

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Papers.DihedralHSP04.MainResults

/-- The full modular label selected by one control mask. -/
def fullLabel {N l : ℕ} (y : Fin (l + 4) → ZMod N) (b : Mask l) : ZMod N :=
  ∑ j, if b j then y j else 0

/-- The tensor product of phase qubits, whose phase accumulates the marked labels. -/
def maskInput {N l : ℕ} [NeZero N] (s : ZMod N)
    (y : Fin (l + 4) → ZMod N) : QState (Mask l) :=
  fun b => Uniform (Mask l) b * ZMod.stdAddChar (s * fullLabel y b)

/-- The executed modular subset-sum query on a clean answer register. -/
def computeMask {N l : ℕ} [NeZero N] (s : ZMod N)
    (y : Fin (l + 4) → ZMod N) (low : SampleSpace l) :
    QState (Mask l × ZMod (2 ^ l)) :=
  Run (AddOracle (fun b => dotMod l b low)) [Step.query] (TensorState (maskInput s y) (Ket 0))

/-- The label measurement has support precisely inside its computed modular fibre. -/
theorem mask_compute_amplitude {N l : ℕ} [NeZero N] (s : ZMod N)
    (y : Fin (l + 4) → ZMod N) (low : SampleSpace l) (b : Mask l) (z : ZMod (2 ^ l)) :
    computeMask s y low (b, z) =
      if z = dotMod l b low then maskInput s y b else 0 := by
  unfold computeMask
  exact run_addOracle_zero_apply _ _ _ _

/-- Select two classically identified masks of the measured fibre and relabel them as a qubit. -/
def selectPair {N l : ℕ} [NeZero N] (s : ZMod N)
    (y : Fin (l + 4) → ZMod N) (low : SampleSpace l)
    (a b : Mask l) (z : ZMod (2 ^ l)) : QState Bool :=
  fun t => Collapse (computeMask s y low) {(a, z), (b, z)} (if t then (b, z) else (a, z))

/-- The selected branch has exactly the new label prescribed by Regev's subset-sum combination.
The common amplitude is factored out before normalization. -/
theorem selected_relative_phase {N l : ℕ} [NeZero N] (s : ZMod N)
    (y : Fin (l + 4) → ZMod N) (low : SampleSpace l) (a b : Mask l)
    (z : ZMod (2 ^ l)) (ha : dotMod l a low = z) (hb : dotMod l b low = z) :
    selectPair s y low a b z =
      fun t => maskInput s y a * if t
        then dihedralQubitPhase N s (fullLabel y b - fullLabel y a)
        else 1 := by
  funext t
  cases t with
  | false =>
      simp [selectPair, collapse_apply, mask_compute_amplitude, ha]
  | true =>
      simp only [selectPair, ite_true, collapse_apply, Finset.mem_insert,
        Finset.mem_singleton, or_true, mask_compute_amplitude, hb]
      unfold maskInput Uniform
      rw [dihedralQubitPhase_eq_stdAddChar]
      rw [mul_assoc, ← ZMod.stdAddChar.map_add_eq_mul]
      congr 2
      ring

/-- The modular decoding rule inherited by the selected difference: equal low bits give zero
low bits on the new labelled qubit. -/
theorem combined_low_zero {l : ℕ} (low : SampleSpace l) (a b : Mask l) (z : ZMod (2 ^ l))
    (ha : dotMod l a low = z) (hb : dotMod l b low = z) :
    dotCoeff l (maskSub l a b) low = 0 := by
  rw [dotCoeff_maskSub, ha, hb, sub_self]

/-- Reducing a full label commutes with the subset sum in the answer register. -/
theorem full_label_reduce {N l : ℕ} (h : 2 ^ l ∣ N)
    (y : Fin (l + 4) → ZMod N) (b : Mask l) :
    ZMod.castHom h (ZMod (2 ^ l)) (fullLabel y b) =
      dotMod l b (fun j => ZMod.castHom h (ZMod (2 ^ l)) (y j)) := by
  unfold fullLabel dotMod
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases b j <;> simp

/-- When the low register is taken from the full labels, the actual new phase label reduces
to zero modulo the subset-sum modulus. -/
theorem same_fibre_difference {N l : ℕ} (h : 2 ^ l ∣ N)
    (y : Fin (l + 4) → ZMod N) (a b : Mask l) (z : ZMod (2 ^ l))
    (ha : dotMod l a (fun j => ZMod.castHom h (ZMod (2 ^ l)) (y j)) = z)
    (hb : dotMod l b (fun j => ZMod.castHom h (ZMod (2 ^ l)) (y j)) = z) :
    ZMod.castHom h (ZMod (2 ^ l)) (fullLabel y b - fullLabel y a) = 0 := by
  rw [map_sub, full_label_reduce, full_label_reduce, ha, hb, sub_self]

end Qatlib.Papers.DihedralHSP04.MaskInterference
