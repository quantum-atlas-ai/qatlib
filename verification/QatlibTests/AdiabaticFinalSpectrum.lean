/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdiabLimit07.MainResults.FinalSpectrumRuntime

/-!
# Consumer for the three-level final Hamiltonian

The final energy function takes values in the explicit three-level spectrum `0, 1, 2`.
The consumer uses the full interpolation from the original computational basis.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.AdiabaticFinalSpectrum

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults

/-- The final-spectrum theorem applies to an interpolation with three final energy levels and
bounds its solution probability in terms of the complement of the top energy block. -/
theorem three_level_final_hamiltonian {n q : ℕ}
    (F : Fin (q + 1) → ℝ) (qIdx : Reg n → Fin (q + 1))
    (pIdx : Reg n → Fin 3) (s : ℝ → ℝ) (hs₀ : ∀ t, 0 ≤ s t) (hs₁ : ∀ t, s t ≤ 1)
    (ψ : ℝ → QState (Reg n)) (T : ℝ) (hT : 0 ≤ T)
    (hSchrod : SchrodingerIVP
      (fun t => genHamiltonian (s t) (hadamardHamiltonian F qIdx)
        (computationalHamiltonian (fun j : Fin 3 => (j.val : ℝ)) pIdx)) ψ T)
    (hnorm : ∀ t ∈ Set.Icc 0 T, Normalized (ψ t)) (hinit : InitialUniform ψ) :
    solutionProb pIdx (ψ T) ≤ (solutionSet pIdx).card *
      ((4 * eigenspaceComplementDim pIdx (2 : Fin 3) * T + 1) / Real.sqrt ((2 : ℝ) ^ n)) := by
  have hmon : Monotone (fun j : Fin 3 => (j.val : ℝ)) :=
    fun a b h => by
      change a.val ≤ b.val at h
      change (a.val : ℝ) ≤ (b.val : ℝ)
      exact_mod_cast h
  have hmax (j : Fin 3) : (j.val : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    final_spectrum_success_bound (p := 2) F qIdx (fun j => (j.val : ℝ))
      pIdx 2 hmon (by norm_num) 2 hmax s hs₀ hs₁ ψ T hT hSchrod hnorm hinit

end QatlibTests.AdiabaticFinalSpectrum
