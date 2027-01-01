/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit uniform constants for equations (18) and (19)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}


/-- A size normalization for grouped layer lists. The
constant K can be held fixed as the number of sites varies.
Both quantities are actual computable matrix-norm sums. -/
def LinearSize (xs : List (Matrix (Fin D) (Fin D) ℂ)) (N : ℕ) (K : ℝ) :=
  mass xs ≤ K*N ∧ budget xs ≤ K*N

/-- Uniform diagonal estimate at an explicit linear size
scale, with no implicit constant depending on the gap. -/
theorem LinearSize.diagonal {N : ℕ} {K : ℝ}
    (h : LinearSize xs N K) (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*(K*N) ≤ 1/10) (hf : Effective (productStep t xs) F t)
    (hv : ‖v‖ = 1) (hc : Cancels xs v) :
    ‖⟪v,act (F-xs.sum) v⟫_ℂ‖ ≤ 8*K^2*N^2*t^2 := by
  have hm' := (mul_le_mul_of_nonneg_left h.1 ht.le).trans hm
  have h₀ := (sums_nonneg xs).1.trans h.1
  refine (diagonal_energy hl ht hm' hf hv hc).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 8*t^2))
    h.2 (sums_nonneg xs).2 (by positivity)).trans_eq (by ring)

/-- A first inverse power of the gap fits the displayed
maximum in (19) on either side of one. -/
theorem inverse_to_max (gap : ℝ) : 1/gap ≤ max 1 (1/gap^2) := by
  rcases le_total (1/gap) 1 with h|h
  · exact h.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hu := le_self_pow₀ h (by decide : 2 ≠ 0)
  simpa only [div_pow,one_pow] using hu

/-- The scale in (19) with the explicit constant 12 K². -/
theorem LinearSize.shift {N : ℕ} {K : ℝ} (h : LinearSize xs N K) (hg : 0 < gap)
    (t : ℝ) :
    8*t^2*mass xs*budget xs + 4*t^2*(budget xs)^2/gap ≤
      12*K^2*N^2*t^2*max 1 (1/gap^2) := by
  obtain ⟨ha,hb⟩ := sums_nonneg xs
  have hc := ha.trans h.1
  let C := t^2*(K*N)^2
  have hh : 0 ≤ C := by unfold C;positivity
  have h₁ : 8*t^2*mass xs*budget xs ≤ 8*C := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 8*t^2))
      h.2 hb (by positivity)).trans_eq (by unfold C;ring)
  have h₂ : 4*t^2*(budget xs)^2/gap ≤ 4*C*(1/gap) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb h.2 2) (by positivity : 0 ≤ 4*t^2)) hg.le).trans_eq
      (by unfold C;ring)
  have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ 8*C)
    (le_max_left 1 (1/gap^2))
  have h₄ := mul_le_mul_of_nonneg_left (inverse_to_max gap) (by positivity : 0 ≤ 4*C)
  exact (add_le_add (h₁.trans h₃) (h₂.trans h₄)).trans_eq (by unfold C;ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
