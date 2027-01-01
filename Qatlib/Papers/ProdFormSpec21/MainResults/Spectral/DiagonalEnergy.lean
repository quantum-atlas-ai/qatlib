/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LogExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The diagonal expectation of the actual principal generator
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


/-- The cancellation condition of (18), stated directly on
the ordered commutator coefficient in the input eigenvector. -/
def Cancels (xs : List (Matrix (Fin D) (Fin D) ℂ))
    (v : EuclideanSpace ℂ (Fin D)) := ⟪v,act (leading xs) v⟫_ℂ = 0

/-- The induced matrix operator norm bounds any matrix element
between two unit vectors, as well as arbitrary unnormalized ones. -/
theorem matrix_element (F : Matrix (Fin D) (Fin D) ℂ)
    (v w : EuclideanSpace ℂ (Fin D)) :
    ‖⟪v,act F w⟫_ℂ‖ ≤ ‖v‖*(‖F‖*‖w‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (act_le _ _) (norm_nonneg _))

/-- Exact diagonal value of the signed linear coefficient. -/
theorem diagonal_term (F : Matrix (Fin D) (Fin D) ℂ)
    (v : EuclideanSpace ℂ (Fin D)) (s : ℝ) :
    ⟪v,act (s • rotate F) v⟫_ℂ = (s:ℂ)*(-Complex.I)*⟪v,act F v⟫_ℂ := by
  have he : s • rotate F = ((s:ℂ)*(-Complex.I)) • F := by
    ext i j
    simp [rotate,Complex.real_smul,Matrix.smul_apply,mul_assoc]
  rw [he,map_smul,_root_.smul_apply,inner_smul_right]

/-- The first derivative term in an effective energy
expectation has a certified quadratic remainder for the
actual matrix logarithm. This holds without cancellation. -/
theorem diagonal_expansion (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (hf : Effective (productStep t xs) F t) (hv : ‖v‖ = 1) :
    ‖⟪v,act (F-xs.sum) v⟫_ℂ - ((t/2:ℝ):ℂ)*(-Complex.I)*⟪v,act (leading xs) v⟫_ℂ‖ ≤
      8*t^2*mass xs*budget xs := by
  have hh := matrix_element (omitted F xs t) v v
  rw [hv,mul_one,one_mul] at hh
  rw [← diagonal_term,← inner_sub_right,← act_sub]
  exact hh.trans (log_expansion hl ht hm hf)

/-- Equation (18) with a concrete constant for the actual
effective Hamiltonian under the cancellation assumption. -/
theorem diagonal_energy (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (hf : Effective (productStep t xs) F t)
    (hv : ‖v‖ = 1) (hc : Cancels xs v) :
    ‖⟪v,act (F-xs.sum) v⟫_ℂ‖ ≤ 8*t^2*mass xs*budget xs := by
  have hh := diagonal_expansion hl ht hm hf hv
  unfold Cancels at hc
  rwa [hc,mul_zero,sub_zero] at hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
