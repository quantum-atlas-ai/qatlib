/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity

/-! Consumers of the actual Fourier density entries in the fixed preprint. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.HiddenShiftFourier

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address offset)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity
  (fourierDensity fourierDensity_apply fourierCopies fourierCopies_apply)

/-- In a three-frequency example the positive-sign Fourier transform retains the standard
character inside a block and has zero matrix entry between two different frequencies. -/
theorem signed_frequency_block :
    fourierDensity (1 : ZMod 3) ((1, 1) : Address 2 3) (0, 1) =
        (6 : ℂ)⁻¹ * ZMod.stdAddChar (1 : ZMod 3) ∧
      fourierDensity (1 : ZMod 3) ((1, 1) : Address 2 3) (0, 2) = 0 := by
  constructor
  · rw [fourierDensity_apply, ite_eq_left rfl]
    have phase : (1 : ZMod 3) *
        (((1 : Fin 2).val : ZMod 3) * 1 - ((0 : Fin 2).val : ZMod 3) * 1) = 1 := by decide
    rw [phase]
    norm_num
  · rw [fourierDensity_apply, ite_eq_right (by decide : (1 : ZMod 3) ≠ 2)]

/-- Two genuine oracle preparations have no joint Fourier coherence between different
frequency vectors. -/
theorem queried_copies_dephase :
    fourierCopies (offset (M := 2) (1 : ZMod 2)) 2
      (fun _ => (0, 0)) (fun _ => (1, 1)) = 0 := by
  have rowStep (b : ℕ) (hb : b + 1 < 2) (x : ZMod 2) :
      offset 1 ((⟨b, by omega⟩, x) : Address 2 2) =
        offset 1 ((⟨b + 1, hb⟩, x + 1) : Address 2 2) := by
    simp only [offset, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  have injective : Function.Injective (fun x : ZMod 2 =>
      offset 1 ((0, x) : Address 2 2)) := by
    intro a b hab
    simpa [offset] using hab
  rw [fourierCopies_apply 1 _ rowStep injective]
  exact ite_eq_right (by decide : (fun _ : Fin 2 => (0 : ZMod 2)) ≠ fun _ => 1)

end QatlibTests.HiddenShiftFourier
