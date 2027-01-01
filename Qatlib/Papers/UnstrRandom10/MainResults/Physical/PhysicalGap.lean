/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.FieldCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical ground energy and the attained gap over the entire path

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Ground energy of the scrambled Hamiltonian. -/
def energy (π : Equiv.Perm (Bits n)) (s : ℝ) := bottom (cost π) s

/-- Separation of the two lowest energies counted with multiplicity. -/
def gap (π : Equiv.Perm (Bits n)) (s : ℝ) := upper (cost π) s - energy π s

/-- The minimum in Theorem 2, with endpoints included. -/
def minGap (π : Equiv.Perm (Bits n)) := sInf (gap π '' Icc (0:ℝ) 1)

/-- The first energy is the actual least eigenvalue of (3). -/
theorem energy_lowest (π : Equiv.Perm (Bits n)) (s : ℝ) :
    IsLowestEigenvalue (model π s) (energy π s) :=
  low_is_lowest (field_hermitian _ _)

/-- Nonnegativity of the instantaneous gap. -/
theorem gap_nonneg (π : Equiv.Perm (Bits n)) (s : ℝ) :
    0 ≤ gap π s := sub_nonneg.mpr (low_le (field_hermitian (cost π) s) (nextIndex _))

/-- Continuity uses the form estimate and allows crossings. -/
theorem gap_continuous [NeZero n] (π : Equiv.Perm (Bits n)) : Continuous (gap π) := by
  have l : ∀ s t : ℝ, dist (energy π s) (energy π t) ≤ (n:ℝ) * dist s t := by
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    exact compare_low (cost_range π) s t
  have u : ∀ s t : ℝ, dist (upper (cost π) s) (upper (cost π) t) ≤ (n:ℝ) * dist s t := by
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    exact compare_upper (cost_range π) s t
  exact (LipschitzWith.of_dist_le' u).continuous.sub (LipschitzWith.of_dist_le' l).continuous

/-- The minimum is realized by an actual interpolation parameter. -/
theorem minGap_attained [NeZero n] (π : Equiv.Perm (Bits n)) :
    ∃ s ∈ Icc (0:ℝ) 1, minGap π = gap π s ∧ ∀ t ∈ Icc (0:ℝ) 1, gap π s ≤ gap π t := by
  obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (gap_continuous π).continuousOn
  have ha : IsLeast (gap π '' Icc (0:ℝ) 1) (gap π s) := by
    refine ⟨mem_image_of_mem _ hs,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h ht
  exact ⟨s,hs,ha.csInf_eq,fun _ ht => h ht⟩

/-- A lower bound for the minimum applies at any selected parameter. -/
theorem minGap_le (π : Equiv.Perm (Bits n)) (hs : s ∈ Icc (0:ℝ) 1) :
    minGap π ≤ gap π s := by
  apply csInf_le _ (mem_image_of_mem _ hs)
  refine ⟨0,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact gap_nonneg _ _

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
