/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# The comparison argument for the top eigenket

Replacing components by their moduli cannot lower the energy when
the off-diagonal entries are nonnegative. Diagonal energies can have
either sign. No assumption on the phases of the maximizing ket is made.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- A matrix acting on the Euclidean complex ket space. -/
abbrev op (A : Matrix ι ι ℂ) := (toEuclideanCLM (𝕜 := ℂ) (n := ι)) A

/-- A real, nonnegative off-diagonal part. -/
def NonnegativeLinks (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, i ≠ j → ∃ r : ℝ, 0 ≤ r ∧ A i j = (r:ℂ)

/-- Replace each component by its norm, in the same complex register. -/
def positiveKet (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => (‖x i‖ : ℂ))

omit [DecidableEq ι] in
/-- Removing phases does not change normalization. -/
theorem positive_norm (x : EuclideanSpace ℂ ι) : ‖positiveKet x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq,positiveKet]

private theorem matrix_energy (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    energy (op A) x =
      ∑ i, ∑ j, (A i j * x j * star (x i)).re := by
  change RCLike.re ⟪op A x,x⟫_ℂ = _
  unfold op
  rw [inner_re_symm,EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM]
  simp only [mulVec,dotProduct,Pi.star_apply,Finset.sum_mul,RCLike.re_to_complex,
    Complex.re_sum]

omit [Fintype ι] in
private theorem compare_entry (hn : NonnegativeLinks A) (x : EuclideanSpace ℂ ι) (i j : ι) :
    (A i j * x j * star (x i)).re ≤ (A i j * positiveKet x j * star (positiveKet x i)).re := by
  simp only [mul_assoc,Complex.star_def,positiveKet,WithLp.ofLp_toLp,Complex.conj_ofReal]
  by_cases h : i = j
  · subst j
    rw [Complex.mul_conj',sq]
  · obtain ⟨r,hr,he⟩ := hn i j h
    have hb := (le_abs_self _).trans (Complex.abs_re_le_norm (x j * (starRingEnd ℂ) (x i)))
    rw [norm_mul,Complex.norm_conj] at hb
    rw [he,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left hb hr

/-- The nonnegative ket is at least as good as the original one. -/
theorem energy_modulus (hn : NonnegativeLinks A) (x : EuclideanSpace ℂ ι) :
    energy (op A) x ≤ energy (op A) (positiveKet x) := by
  rw [matrix_energy,matrix_energy]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => compare_entry hn x i j

/-- For a top unit eigenvector, its entrywise absolute value is again
a top eigenvector. -/
theorem modulus_eigen [Nonempty ι] (ha : Aᴴ = A) (hn : NonnegativeLinks A)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (he : energy (op A) x = peak (op A)) :
    op A (positiveKet x) =
      (peak (op A) : ℂ) • positiveKet x := by
  have hu : ‖positiveKet x‖ = 1 := (positive_norm x).trans hx
  have hs : IsSelfAdjoint (op A) := by
    unfold op
    rw [IsSelfAdjoint,← map_star,Matrix.star_eq_conjTranspose,ha]
  exact peak_eigen hs hu (le_antisymm (energy_le _ hu) (he.symm.trans_le (energy_modulus hn x)))

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
