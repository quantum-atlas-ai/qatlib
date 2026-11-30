/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HamInversion26.SpinInversion.SpectralRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Strict consumer for a three-eigenspace spectrum routed using one forward call. -/

set_option warningAsError true
open scoped Kronecker Matrix
open Qatlib.Papers.HamInversion26.SpinInversion.Model
open Qatlib.Papers.HamInversion26.SpinInversion.SpectralSumset
open Qatlib.Papers.HamInversion26.SpinInversion

namespace QatlibTests.Papers.HamInversion26.SpectralRouting

private def spectrum (i : Fin 3) : ℝ := ((i : ℕ) : ℝ) - 1

/-- Reversing the index negates the eigenvalue in the spectrum −1, 0, 1. -/
private theorem reverse_spectrum (i : Fin 3) : spectrum i.rev = -spectrum i := by
  fin_cases i <;> norm_num [spectrum, Fin.rev]

/-- One query suffices for this three-eigenvalue spectrum, with no leakage from the clean
initial query register. -/
theorem three_eigenvalues_one_query :
    ∃ w : Word (Fin 3 × Fin 3) 1, FixedGatesUnitary w ∧
      ∀ (t : ℝ) (out : Fin 3 × Fin 3) (input : Fin 3), out.2 ≠ 0 →
        w.eval ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spectralUnitary spectrum t) out (input, 0) = 0 := by
  have hw : KappaWitness (Finset.univ.image spectrum) 1 := by
    refine ⟨0, ?_⟩
    intro eigenvalue hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨{spectrum i.rev}, by simp, ?_, ?_⟩
    · intro val hval
      rw [Multiset.mem_singleton] at hval
      rw [hval]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · simpa using reverse_spectrum i
  obtain ⟨_, w, hunitary, _, hclean⟩ := spectral_sumset_routing 0 spectrum hw
  refine ⟨w, hunitary, fun t out input hne => ?_⟩
  simpa [hne] using hclean t out input

end QatlibTests.Papers.HamInversion26.SpectralRouting
