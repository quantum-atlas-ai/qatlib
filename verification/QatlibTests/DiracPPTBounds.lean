/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.PPTCompose26.Composition.NormalizedIndex
import Qatlib.Papers.YepezCovariant.LatticeStep.MatchedLimit
import Qatlib.Papers.YepezCovariant.VacuumEnergy.SpectralWeight

open Qatlib.Papers.YepezCovariant Qatlib.Papers.PPTCompose26
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Papers.PPTCompose26.Composition Qatlib.Foundations.PPTMatrix.OperatorCones

example : ¬ ∃ ℓ : ℝ, Real.sin ℓ = 1/2 ∧ Real.sin (2*ℓ) = 1 := by
  rintro ⟨ℓ, h₁, h₂⟩
  have hz := shared_massless_cell h₁ (by rw [h₂]; norm_num)
  norm_num at hz

example : 0 < ∫ x in (0 : ℝ)..(4.08557 : ℝ), spectralWeight 0 x :=
  cutoff_energy_pos 0 (by norm_num)

example : ∃ C : QuantumChannel 2 2, IsPPTMap C.map ∧ ebIndex C.map ≠ 2 := by
  obtain ⟨C, hp, _, htwo⟩ := normalized_qubit_index_one
  exact ⟨C, hp, htwo⟩
