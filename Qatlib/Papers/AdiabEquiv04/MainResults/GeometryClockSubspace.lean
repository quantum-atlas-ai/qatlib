/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockPenalty

@[expose] public section

/-!
# A ground vector orthogonal to the legal geometrical clock subspace

The subspace (S) in [AharonovEtAl2007Adiabatic], arXiv v2, §4.3,
is the coordinate span of the legal physical basis words. The clock
penalty printed in §4.4.1 vanishes on a normalized vector in its
orthogonal complement.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The orthogonal coordinate projector onto the legal shape span. -/
def legalWordProjector (n R : ℕ) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun word => LegalShape (shapeOf word)

/-- On a physical basis word with legal shape, the legal projector acts as identity. -/
theorem legal_projector_fixes {n R : ℕ} (word : Basis n R) (h : LegalShape (shapeOf word)) :
    (legalWordProjector n R) *ᵥ basisKet word = basisKet word := by
  classical
  rw [legalWordProjector, basisProj_mulVec]
  funext v
  by_cases hv : v = word
  · subst v
    simp [h]
  · simp [basisKet, hv]

/-- On a physical basis word with illegal shape, the legal projector acts as zero. -/
theorem legal_projector_kills {n R : ℕ} (word : Basis n R) (h : ¬ LegalShape (shapeOf word)) :
    (legalWordProjector n R) *ᵥ basisKet word = 0 := by
  classical
  rw [legalWordProjector, basisProj_mulVec]
  funext v
  by_cases hv : v = word
  · subst v
    simp [h]
  · simp [basisKet, hv]

/-- The printed clock term has zero energy on the orthogonal complement of the legal span. -/
theorem printed_clock_complement_ground {n R : ℕ} (hn : 0 < n) :
    ∃ ψ : Vector (Basis n R), IsGroundVector (printedClockHamiltonian n R) ψ ∧
      (legalWordProjector n R) *ᵥ ψ = 0 ∧ (printedClockHamiltonian n R).mat *ᵥ ψ = 0 := by
  let emptyWord : Basis n R := fun _ => .unborn
  obtain ⟨hShape, hGround, hZero⟩ := printed_clock_illegal_ground (R := R) hn
  exact ⟨basisKet emptyWord, hGround, legal_projector_kills emptyWord hShape, hZero⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
