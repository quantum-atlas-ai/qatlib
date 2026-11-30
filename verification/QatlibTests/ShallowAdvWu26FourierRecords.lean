/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShallowAdvWu26.ShallowPower.FourierRecords
import Mathlib.Tactic.NormNum

open Qatlib.Papers.ShallowAdvWu26.ShallowPower

namespace QatlibTests.ShallowAdvWu26FourierRecords

example : affineLineQftMass (2 : ZMod 6) 1 2 2 = 1 / 6 := by
  have h : (2 : ZMod 6) = -(2 * 2) := by decide
  rw [affine_line_qft_mass_eq, ite_eq_left h, Nat.cast_ofNat, one_div]

example : affineLineQftMass (2 : ZMod 6) 1 2 1 = 0 := by
  have h : (1 : ZMod 6) ≠ -(2 * 2) := by decide
  rw [affine_line_qft_mass_eq, ite_eq_right h]

example : (∑ d : ZMod 6, affineLineQftMass (2 : ZMod 6) 1 2 d) = 1 / 6 := by
  simpa only [Nat.cast_ofNat, one_div] using
    affine_line_qft_first_record (2 : ZMod 6) 1 2

example :
    (∑ c : {c : ZMod 6 // Nat.Coprime c.val 6},
        ∑ d : ZMod 6, affineLineQftMass (2 : ZMod 6) 1 c d) = 1 / 3 := by
  have ht : Nat.totient 6 = 2 := by decide
  norm_num [affine_line_qft_coprime_probability, ht]

end QatlibTests.ShallowAdvWu26FourierRecords
