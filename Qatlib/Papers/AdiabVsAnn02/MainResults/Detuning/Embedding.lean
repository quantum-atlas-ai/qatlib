/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The lowest energy and all sufficiently low full-space eigenvectors
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open Annealing WeightSector
variable {x y : Bits n → ℝ} {z w : Bits n} {d E₀ μ g : ℝ}
open StrongField (clip basis_dot basis_injective)
variable {V₀ : ℕ → ℝ} {v : Fin (n+1) → ℝ}

/-- Physical ordered gap without restricting the bit space. -/
def allGapAt (q n : ℕ) (s : ℝ) := lowTwoGapD (matrix q n s) (symmetric q n s)

/-- The full bit basis contains at least two vectors when n is positive. -/
theorem card_cube (hn : 0 < n) : 2 ≤ Fintype.card (Bits n) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact (show 2 ≤ n+1 by omega).trans Nat.lt_two_pow_self

/-- Squared norm in the full real bit basis agrees with the symmetric norm. -/
theorem basis_norm (v : Fin (n+1) → ℝ) :
    ∑ z, ((basis n *ᵥ v) z)^2 = ∑ i, (v i)^2 := by
  simpa only [dotProduct,sq] using basis_dot v v

/-- A normalized vector is nonzero. -/
theorem nonzero {ι : Type} [Fintype ι] {y : ι → ℝ} (hy : ∑ i, (y i)^2 = 1) :
    y ≠ 0 := by
  rintro rfl
  simp at hy

/-- Lifting the positive sector vector realizes the actual full minimum. -/
theorem ground_ref (h : Mode q n s V₀) :
    Ground (matrix q n s) (basis n *ᵥ clip n V₀) := by
  have hn := h.1
  obtain ⟨x,hx,he,_⟩ := separated (symmetric q n s) (card_cube (by omega))
  have hf := (field_lower h.1 h.time.2).1.trans_le (field_lower h.1 h.time.2).2
  have hh := bottom_eigen (reference_rows h) (lifted_positive h) (cube_rows he)
    hf.le (nonzero hx.1)
  refine ⟨(basis_norm _).trans h.ground.1,fun y hy => ?_⟩
  rw [basis_mean]
  exact hh.trans (hx.2 _ hy)

/-- Every full minimizing vector has the sector ground energy. -/
theorem ground_energy (h : Mode q n s V₀) (hx : Ground (matrix q n s) x) :
    mean x (matrix q n s) = lowest q n s V₀ := by
  have hg := ground_ref h
  rw [lowest,← basis_mean]
  exact le_antisymm (hx.2 _ hg.1) (hg.2 _ hx.1)

/-- Any vector within the inverse polynomial window above the bottom is
exactly a vector of the normalized weight sector. -/
theorem low_embedding (hn : 64 ≤ n) (h : Mode q n s V₀)
    (hy : matrix q n s *ᵥ y = μ • y) (hg : μ-lowest q n s V₀ < spacing q n) :
    ∃ v : Fin (n+1) → ℝ, basis n *ᵥ v = y := by
  apply in_range
  intro i j z
  rcases eq_or_ne i j with rfl|hne
  · simp
  by_contra he
  have hz : skew y i j ≠ 0 := fun hh => he (sub_eq_zero.mp (congrFun hh z))
  exact hg.not_ge (outside hn h (cube_rows hy) hne hz)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
