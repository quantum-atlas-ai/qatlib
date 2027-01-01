/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.NormalizedFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algebraic ordering of the reversible transition eigenvalues

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

namespace Balanced

open Polynomial

/-- Read the eigenvalues of the transition matrix from the normalized Laplacian. -/
def eigenvalue (P : ReversibleFlow V) (i : V) := 1-(lap_real P).eigenvalues i

/-- Complete characteristic polynomial of the actual transition matrix. -/
theorem characteristic (hp : ∀ i, 0 < P.mass i) :
    (kernel P).charpoly = ∏ i, (X - C (eigenvalue P i)) := by
  let U := (lap_real P).eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U
  have h : normalized P = e (diagonal (eigenvalue P)) := by
    have he : diagonal (eigenvalue P) = (1 : Matrix V V ℝ) -
        diagonal (RCLike.ofReal ∘ (lap_real P).eigenvalues) := by
      rw [← diagonal_one,diagonal_sub]
      rfl
    have hl : e (diagonal (RCLike.ofReal ∘ (lap_real P).eigenvalues)) = lap P :=
      (lap_real P).spectral_theorem.symm
    rw [he,map_sub,map_one,hl,lap,sub_sub_cancel]
  rw [charpoly_eq hp,h]
  unfold e
  rw [Unitary.conjStarAlgAut_apply,charpoly_mul_comm,← Matrix.mul_assoc]
  simp [charpoly_diagonal]

/-- The energy is the full quadratic form in stationary coordinates. -/
theorem energy (hp : ∀ i, 0 < P.mass i) (f : V → ℝ) :
    qform (lap P) (root P*f) = P.energy f := by
  rw [P.energy_eq_second_moment_sub,qform,lap,sub_mulVec,one_mulVec,dotProduct_sub]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Pi.mul_apply,mass]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [apply_normalized hp,Pi.mul_apply,mul_comm (root P i),mul_assoc,
      mul_div_cancel₀ _ (positive hp i).ne',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

variable [Nonempty V]

/-- The smallest Laplacian eigenvalue is zero and the largest transition eigenvalue is one. -/
theorem top_eigenvalue (hp : ∀ i, 0 < P.mass i) :
    low (lap_real P) = 0 ∧ eigenvalue P (bottomIndex V) = 1 := by
  have ha := trial (lap_real P) (root P)
  rw [unit,qform,stationary hp,dotProduct_zero,mul_one] at ha
  have hb := P.energy_nonneg (ground (lap_real P)/root P)
  rw [← energy hp,reweight (positive hp),qform_of_eigenvector _ _ _ (ground_eq _),
    ground_unit,mul_one] at hb
  have hl := le_antisymm ha hb
  exact ⟨hl,by rw [eigenvalue,show (lap_real P).eigenvalues (bottomIndex V) = 0 from hl,
    sub_zero]⟩

/-- All the eigenvalues other than the selected top entry are bounded by the second entry. -/
theorem order (P : ReversibleFlow V) (i : V) (h : i ≠ bottomIndex V) :
    eigenvalue P i ≤ eigenvalue P (nextIndex V) ∧
      eigenvalue P (nextIndex V) ≤ eigenvalue P (bottomIndex V) :=
  ⟨sub_le_sub_left (second_le (lap_real P) i h) _,sub_le_sub_left (low_le (lap_real P) _) _⟩

end Balanced

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
