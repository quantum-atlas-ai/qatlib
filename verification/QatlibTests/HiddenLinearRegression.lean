/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenLinear02.Classical
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

set_option warningAsError true

open Qatlib.Papers.HiddenLinear02
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.HiddenLinearRegression

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def χ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 5)

example : Quantum.inPlaceProbability χ (3 : ZMod 5) (Equiv.swap 0 1) 3 = 1 := by
  simp [Quantum.in_place_probability χ
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _)]

example : Quantum.inPlaceProbability χ (3 : ZMod 5) (Equiv.swap 0 1) 0 = 0 := by
  rw [Quantum.in_place_probability χ (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _)]
  exact ite_eq_right (by decide)

example : Quantum.valueReadout χ (3 : ZMod 5) (Equiv.refl _) 0 0 0 ≠ 0 :=
  Quantum.value_readout_wrong_label _ (by decide)

example : QueryCount (Quantum.slopeCircuit χ) = 1 :=
  (Quantum.one_query_exact χ (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _)
    3 (Equiv.swap 0 1)).2.2.1

private def oneQuery : Classical.Strategy (ZMod 5) 1 where
  query := fun _ _ => (0, 0)
  guess := fun u => u 0
  causal := fun _ _ _ _ => rfl
  distinct := fun _ _ _ _ => Subsingleton.elim _ _

example : (Nat.card {p // Classical.Successful oneQuery p} : ℝ) /
    Nat.card (ZMod 5 × Equiv.Perm (ZMod 5)) ≤ 2 / 5 := by
  convert Classical.uniform_success_le oneQuery (by rw [ZMod.card]; omega) using 1
  norm_num [ZMod.card]

end QatlibTests.HiddenLinearRegression
