/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AlgGeomCode25.MainResults.PrangeLists
import Qatlib.Papers.AlgGeomCode25.MainResults.ResidualLists
import Qatlib.Papers.AdiabNoSign20.MainResults.PaddingLabels

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AlgGeomCode25.MainResults
open Qatlib.Foundations.FiniteCounts.SubsetIncidence
open Qatlib.Papers.AdiabNoSign20.MainResults (remaining_active_fraction)
open scoped BigOperators

example : Nat.card {p : GaloisField 2 2 × GaloisField 2 2 // p.2 ^ 2 + p.2 = p.1 ^ 3} = 8 :=
  four_symbol_point_count

example (F : Finset (Fin 25)) : 2 * F.card ≠ 25 :=
  odd_alphabet_half_density (A := Fin 25) (by decide) F

example (a : Fin 4) (F : Finset (Fin 4)) (hF : F.card = 2) :
    (Nat.card {π : Equiv.Perm (Fin 4) // π a ∈ F} : ℝ) / Nat.card (Equiv.Perm (Fin 4)) = 1/2 := by
  rw [uniform_permutation_hit_fraction, hF]
  norm_num

example (word : Fin 8 → Fin 4) (lists : Fin 8 → Finset (Fin 4))
    (h : ∀ i ∉ ({0} : Finset (Fin 8)), (lists i).card = 2) :
    (∑ ω : Fin 8 → Equiv.Perm (Fin 4), residualScore {0} word lists ω) /
      Fintype.card (Fin 8 → Equiv.Perm (Fin 4)) = 9/2 := by
  rw [equal_list_expectation _ _ _ 2 h]
  norm_num
