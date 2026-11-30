/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TensorHyper20.ThcFactors.OrbitalNormalization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Normalization checks for zero and nonzero auxiliary orbitals

The first orbital is zero and the second has its only coordinate equal to two.
The rescaling erases the first row's coupling and rescales the second diagonal.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.TensorHyper20.ThcFactors

/-- Two auxiliary orbitals in a one-coordinate spatial basis. -/
private noncomputable def orbitals (μ : Fin 2) (_ : Fin 1) : ℝ :=
  if μ = 0 then 0 else 2

/-- The zero orbital becomes a unit coordinate vector and its couplings vanish. -/
example : normalizedOrbital orbitals 0 0 0 = 1 ∧
    rescaledCoupling orbitals (fun _ _ => 3) 0 1 = 0 := by
  norm_num [normalizedOrbital, rescaledCoupling, orbitalSquaredNorm, Fin.sum_univ_one, orbitals]

/-- The nonzero orbital becomes a unit vector and its diagonal coupling scales by sixteen. -/
example : normalizedOrbital orbitals 0 1 0 = 1 ∧
    rescaledCoupling orbitals (fun _ _ => 3) 1 1 = 48 := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1
    norm_num
  norm_num [normalizedOrbital, rescaledCoupling, orbitalSquaredNorm, Fin.sum_univ_one, orbitals, hs]
