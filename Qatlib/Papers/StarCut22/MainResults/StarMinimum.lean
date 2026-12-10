/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.FixedCenters
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Selecting the minimum after star contractions

[ApersEtAl22], Algorithm 4.9, retains the best of the contracted
minimum cuts and the original minimum degree. Contractions only
remove candidate shores. A surviving original minimum-cut shore
therefore supplies a matching upper bound for the returned value.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped ENat
open Qatlib.Concepts.StarQuotient.Contraction
open Qatlib.Papers.StarCut22.FixedCenters (IsMinCut min_cut_survives)

namespace Qatlib.Papers.StarCut22.MainResults

variable {V E J : Type*} [Fintype E]

/-- The minimum capacity over nontrivial shores, with infinity when
there is no nontrivial shore. -/
noncomputable def indexedMinimumCut (source target : E → V) (weight : E → ℕ) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ shore : V → Bool, NontrivialShore shore ∧ w = cutValue source target weight shore}

/-- An exhibited minimizing shore gives the value of the indexed minimum. -/
theorem indexed_minimum_of_shore (source target : E → V) (weight : E → ℕ)
    (shore : V → Bool) (hshore : IsMinCut source target weight shore) :
    indexedMinimumCut source target weight = cutValue source target weight shore := by
  apply le_antisymm
  · exact sInf_le ⟨shore, hshore.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨other, ho, rfl⟩
    exact_mod_cast hshore.2 other ho

/-- The projected minimum is at least the original minimum because
each nontrivial projected shore pulls back to an original shore. -/
theorem projected_minimum_lower {G : SimpleGraph V} (a : Assignment G)
    (source target : E → V) (weight : E → ℕ) (shore : V → Bool)
    (hshore : IsMinCut source target weight shore) :
    (cutValue source target weight shore : ℕ∞) ≤
      indexedMinimumCut (a.project ∘ source) (a.project ∘ target) weight := by
  apply le_sInf
  rintro _ ⟨other, ho, rfl⟩
  rw [a.cutValue_project]
  exact_mod_cast hshore.2 _ (Function.Surjective.comp ho a.project_surjective)

/-- When an original minimizing shore survives a contraction, the
projected minimum is exactly the original minimum. -/
theorem projected_minimum_exact {G : SimpleGraph V} (a : Assignment G)
    (source target : E → V) (weight : E → ℕ) (shore : V → Bool)
    (hshore : IsMinCut source target weight shore) (h : a.Survives shore) :
    indexedMinimumCut (a.project ∘ source) (a.project ∘ target) weight =
      cutValue source target weight shore := by
  obtain ⟨hmin, hvalue⟩ := min_cut_survives a source target weight shore hshore h
  rw [indexed_minimum_of_shore _ _ _ _ hmin, hvalue]

variable [Fintype J]

/-- The final choice of the high-degree branch, taking the minimum
of the degree and the exact values of the projected cuts. -/
noncomputable def starMinimumOutput {G : SimpleGraph V} (delta : ℕ)
    (source target : E → V) (weight : E → ℕ) (trials : J → Assignment G) : ℕ∞ :=
  min (delta : ℕ∞) (Finset.univ.inf fun i =>
    indexedMinimumCut ((trials i).project ∘ source) ((trials i).project ∘ target) weight)

/-- If the degree already attains the minimum, or if any sampled
assignment preserves a minimum shore, the degree-and-trials minimum
returns the original minimum capacity. -/
theorem star_minimum_output_correct {G : SimpleGraph V} (delta : ℕ) (source target : E → V)
    (weight : E → ℕ) (trials : J → Assignment G) (shore : V → Bool)
    (hshore : IsMinCut source target weight shore) (hdelta : cutValue source target weight shore ≤ delta)
    (hsuccess : cutValue source target weight shore = delta ∨ ∃ i, (trials i).Survives shore) :
    starMinimumOutput delta source target weight trials = cutValue source target weight shore := by
  unfold starMinimumOutput
  apply le_antisymm
  · rcases hsuccess with h | ⟨i, hi⟩
    · rw [h]
      exact min_le_left _ _
    · refine (min_le_right _ _).trans ((Finset.inf_le (Finset.mem_univ i)).trans ?_)
      rw [projected_minimum_exact (trials i) source target weight shore hshore hi]
  · refine le_min (by exact_mod_cast hdelta) (Finset.le_inf fun i _ => ?_)
    exact projected_minimum_lower (trials i) source target weight shore hshore

end Qatlib.Papers.StarCut22.MainResults
