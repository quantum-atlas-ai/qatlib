/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lipschitz stability of the ordered phase under a unitary perturbation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- Uniform inverse Lipschitz control for actual step
generators within the small phase branch. -/
theorem inverse_lipschitz (hf : F.IsHermitian) (hh : H.IsHermitian)
    (hδ : 0 < δ) (ha : δ*‖F‖ ≤ 5/12) (hb : δ*‖H‖ ≤ 5/12) :
    δ*‖F-H‖ ≤ 6*‖HamiltonianEvolution F δ-HamiltonianEvolution H δ‖ := by
  have hd : 1/6 ≤ 1-δ*(‖F‖+‖H‖) := by linarith only [ha,hb]
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hδ.le)
    (norm_nonneg (F-H))
  linarith only [hx,inverse_estimate hf hh hδ.le]

/-- Within this norm ball a single physical exponential
determines its Hermitian generator uniquely. -/
theorem inverse_equal (hf : F.IsHermitian) (hh : H.IsHermitian)
    (hδ : 0 < δ) (ha : δ*‖F‖ ≤ 5/12) (hb : δ*‖H‖ ≤ 5/12)
    (he : HamiltonianEvolution F δ = HamiltonianEvolution H δ) : F = H := by
  have hd := inverse_lipschitz hf hh hδ ha hb
  rw [he,sub_self,norm_zero,mul_zero] at hd
  by_contra hh'
  exact hd.not_gt (mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr hh')))

/-- For a fixed ordered label the phase variation is bounded
by the norm of the change of the unitary step itself. -/
theorem ordered_phase (hf : F.IsHermitian) (hh : H.IsHermitian)
    (hδ : 0 < δ) (ha : δ*‖F‖ ≤ 5/12) (hb : δ*‖H‖ ≤ 5/12)
    (i : Fin D) :
    ‖phases hf.eigenvalues δ i - phases hh.eigenvalues δ i‖ ≤
      6*‖HamiltonianEvolution F δ-HamiltonianEvolution H δ‖ := by
  refine (phase_lipschitz _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (ordered_label hf hh i) hδ.le).trans
    (inverse_lipschitz hf hh hδ ha hb)

/-- A projection at a selected spectral rank. The same
library ordering is used for both Hamiltonian paths. -/
def level (hf : F.IsHermitian) (i : Fin D) := region hf.eigenvectorBasis {i}

/-- The selected projection is independent of the particular
proof of Hermiticity and of equal matrix presentations. -/
theorem level_agrees (hf : F.IsHermitian) (hh : H.IsHermitian)
    (he : F = H) (i : Fin D) : level hf i = level hh i := by
  subst H
  rfl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
