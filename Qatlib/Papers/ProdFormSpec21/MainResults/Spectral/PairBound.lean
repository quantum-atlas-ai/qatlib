/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PairDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A commutator-sensitive cubic bound for the leading two-layer error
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
open Set
open scoped Topology

/-- The two-layer bound in the product order of the matrix
step, with the leftmost exponential indexed by F. -/
theorem pair_first (hf : F.IsHermitian) (hg : G.IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution F t * HamiltonianEvolution G t -
      HamiltonianEvolution (F+G) t‖ ≤ t^2/2*‖pfComm F G‖ := by
  rw [add_comm F G]
  exact product_formula_lie_two_term D G F t hg hf

/-- Each term of the derivative has an explicit second-order
bound with one factor of the commutator norm. -/
theorem pair_rate (hf : F.IsHermitian) (hg : G.IsHermitian) (hs : 0 ≤ s) :
    ‖pairRate F G s‖ ≤ 3*s^2*(‖F‖+‖G‖)*‖pfComm F G‖ := by
  dsimp only [pairRate]
  refine (norm_add_le _ _).trans ?_
  rw [rotate_norm]
  have h₁ := (norm_mul_le (F+G) _).trans
    (mul_le_mul (norm_add_le F G) (pair_first hf hg s) (norm_nonneg _) (by positivity))
  refine (add_le_add h₁ (norm_sub_le _ _)).trans ?_
  rw [rotate_norm,CStarRing.norm_mul_mem_unitary _ (hamiltonianEvolution_unitary hg s),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  have h₂ := exchange_second hf hs G
  have h₃ := (norm_mul_le (pfComm F G) _).trans
    (mul_le_mul_of_nonneg_left (identity_distance hg hs) (norm_nonneg _))
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ hs,
    (show 0 ≤ ‖F‖*s^2*‖pfComm F G‖ by positivity),
    (show 0 ≤ ‖G‖*s^2*‖pfComm F G‖ by positivity)]

/-- The actual two-layer product differs from evolution and
its leading commutator term by at most a specified cubic
quantity. The estimate is uniform in the Hilbert dimension. -/
theorem pair_bound (hf : F.IsHermitian) (hg : G.IsHermitian) (ht : 0 ≤ t) :
    ‖pairRest F G t‖ ≤ 3*t^3*(‖F‖+‖G‖)*‖pfComm F G‖ := by
  have h₀ : pairRest F G 0 = 0 := by simp [pairRest]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc (0:ℝ) t) => (pair_derivative F G s).hasDerivWithinAt)
    (C := 3*t^2*(‖F‖+‖G‖)*‖pfComm F G‖)
    (fun s (hs : s ∈ Ico (0:ℝ) t) =>
      (pair_rate hf hg hs.1).trans (by have := hs.1;gcongr;exact hs.2.le)) t ⟨ht,le_rfl⟩
  rw [h₀,sub_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
