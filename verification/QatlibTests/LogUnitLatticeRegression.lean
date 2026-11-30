/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.NumberField.LogUnitLattice
import Mathlib.Tactic.NormNum

set_option warningAsError true

open NumberField NumberField.InfinitePlace
open Qatlib.Concepts.NumberField.LogUnitLattice
open Qatlib.Concepts.NumberField.LogUnitLattice.CompactWord

namespace QatlibTests.LogUnitLatticeRegression

example : Module.finrank ℤ (fullLogLattice ℚ) = 0 := by
  have h : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [full_log_lattice_rank]
  change nrRealPlaces ℚ + nrComplexPlaces ℚ - 1 = 0
  rw [nrRealPlaces_eq_one_of_finrank_eq_one h, nrComplexPlaces_eq_zero_of_finrank_eq_one h]

example : fullUnitLog ℚ (Additive.ofMul (-1 : (𝓞 ℚ)ˣ)) = 0 := by
  apply (full_unit_log_eq_zero_iff ℚ _).2
  apply (CommGroup.mem_torsion _).2
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by decide, by simp⟩

private def word : CompactWord 2 := [(0, -13), (1, 3)]

example : payloadBits word = 10 := by decide

example : storageBits (fun _ => List.replicate 8 false) word = 26 := by decide

example (ℓ a : Fin 2 → ℝ) (h : ∀ i, ‖ℓ i - a i‖ ≤ 1 / 16) :
    ‖evaluateLogs ℓ word - evaluateLogs a word‖ ≤ 1 := by
  have he := evaluate_logs_error ℓ a (fun _ => (1 : ℝ) / 16) h word
  norm_num [logError, word] at he
  exact he

end QatlibTests.LogUnitLatticeRegression
