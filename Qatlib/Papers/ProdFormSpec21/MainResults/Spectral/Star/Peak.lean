/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Blocks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact eigenvector at the upper spectral endpoint

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- The positive energy in the sector where every control is active. -/
def target (r : ℕ) : ℝ := Real.sqrt 2 * r

/-- A nonzero eigenvector, scaled to have empty-string amplitude one. -/
def peak (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) : ℂ :=
  if u = empty σ then 1 else if u = flip σ (empty σ) then (Real.sqrt 2:ℂ)-1 else 0

/-- The central permutation has no fixed point. -/
theorem flip_ne (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) : flip σ u ≠ u := by
  intro he
  have h := center σ u
  rw [he] at h
  cases σ u 0 <;> simp_all

/-- Empty-string amplitude of the chosen vector. -/
theorem peak_empty (σ : Fin D ≃ (Fin (r+r+1) → Bool)) : peak σ (empty σ) = 1 := by
  simp [peak]

/-- Its other nonzero component. -/
theorem peak_other (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    peak σ (flip σ (empty σ)) = (Real.sqrt 2:ℂ)-1 := by
  simp [peak, flip_ne]

/-- The target squared is exactly twice the squared bank size. -/
theorem target_sq (r : ℕ) : target r ^ 2 = 2*(r:ℝ)^2 := by
  rw [target, mul_pow, Real.sq_sqrt (by norm_num)]

/-- All inactive sectors have zero amplitude in this vector. -/
theorem peak_off (hu : u ≠ empty σ) (hv : u ≠ flip σ (empty σ)) :
    peak σ u = 0 ∧ peak σ (flip σ u) = 0 := by
  have hh : flip σ u ≠ empty σ := fun h => hv (flip_iff.mp h)
  have hk : flip σ u ≠ flip σ (empty σ) := by
    intro h
    exact hu (by simpa only [twice] using congrArg (flip σ) h)
  simp [peak, hu, hv, hh, hk]

/-- The common vector belongs to the full physical matrix, with the stated energy. -/
theorem peak_eigen (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    total σ *ᵥ peak σ = (target r:ℂ) • peak σ := by
  funext u
  rw [total_action, Pi.smul_apply, smul_eq_mul]
  have hs : sign σ (empty σ) = 1 := by simp [empty, sign]
  have hq : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  by_cases hu : u = empty σ
  · rw [hu, full, full, hs, peak_other, peak_empty, target]
    push_cast
    ring
  by_cases hv : u = flip σ (empty σ)
  · rw [hv, count_flip, count_flip, full, full, twice, opposite, hs, peak_empty, peak_other, target]
    push_cast
    linear_combination -(r:ℂ)*hq
  obtain ⟨ha, hb⟩ := peak_off hu hv
  rw [ha, hb, mul_zero, mul_zero, mul_zero, add_zero]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
