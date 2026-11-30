/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CellularAuto96.MainResults.Counterexample
public import Qatlib.Papers.CellularAuto96.MainResults.CorrectedScope

/-!
# The two shifts after extending the short axis

Extending the period from four to five separates the opposite differences of
length two. The corresponding off-diagonal Gram entries obstruct unitarity.
-/

@[expose] public section

namespace Qatlib.Papers.CellularAuto96.MainResults

open Qatlib.Papers.CellularAuto96.MainResults.SourceCounter

/-- The two-shift kernel on the short axis of period five. -/
noncomputable def periodFiveKernel : Matrix (Fin 5) (Fin 5) ℂ :=
  fun x y => if y.val = (x.val + 1) % 5 then alpha
    else if y.val = (x.val + 4) % 5 then beta else 0

/-- The Gram row on the extended axis has separate, nonzero opposite-shift entries. -/
theorem period_five_gram :
    (periodFiveKernel * star periodFiveKernel) 0 2 = Complex.I / 2 ∧
    (periodFiveKernel * star periodFiveKernel) 0 3 = -Complex.I / 2 := by
  have htwo : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  constructor <;>
    norm_num [periodFiveKernel, alpha, beta, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Fin.sum_univ_succ] <;> apply Complex.ext <;> norm_num [htwo]

/-- The extended two-shift kernel fails the unitary condition. -/
theorem period_five_not_unitary : periodFiveKernel ∉ Matrix.unitaryGroup (Fin 5) ℂ := by
  intro h
  have hz := congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp h) (0 : Fin 5) (2 : Fin 5)
  rw [period_five_gram.1, Matrix.one_apply_ne (by decide)] at hz
  exact Complex.I_ne_zero ((div_eq_zero_iff.mp hz).resolve_right (by norm_num))

/-- The 25 differences in the radius-one two-dimensional box survive reduction modulo 8 and 5. -/
theorem radius_one_box_unaliased :
    Function.Injective (fun p : Fin 5 × Fin 5 =>
      (Int.cast ((p.1.val : ℤ) - 2), Int.cast ((p.2.val : ℤ) - 2)) : Fin 5 × Fin 5 → ZMod 8 × ZMod 5) := by
  decide +kernel

end Qatlib.Papers.CellularAuto96.MainResults
