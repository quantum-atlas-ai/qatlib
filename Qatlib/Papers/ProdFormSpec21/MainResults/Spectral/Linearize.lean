/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Generator
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform linearization of two matrix exponentials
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

/-- Remainder in linearizing the difference of two
Hamiltonian evolutions. -/
def linearRest (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :=
  HamiltonianEvolution F s - HamiltonianEvolution G s - s • rotate (F-G)

/-- Rate after cancelling the leading linear contribution. -/
def linearRate (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :=
  rotate (F*(HamiltonianEvolution F s - HamiltonianEvolution G s) +
    (F-G)*(HamiltonianEvolution G s - 1))

/-- Derivative of the full physical difference after removing
its zeroth-time generator. -/
theorem linear_derivative (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    HasDerivAt (linearRest F G) (linearRate F G s) s := by
  convert! ((generator_derivative F s).sub (generator_derivative G s)).sub
    ((hasDerivAt_id' s).smul_const (rotate (F-G))) using 1
  simp only [one_smul,linearRate,rotate,← smul_sub]
  congr 1
  noncomm_ring

/-- A rate estimate linear in both time and the distance
between the two true generators. -/
theorem linear_rate (hf : F.IsHermitian) (hg : G.IsHermitian) (hs : 0 ≤ s) :
    ‖linearRate F G s‖ ≤ s*(‖F‖+‖G‖)*‖F-G‖ := by
  have hh := hermitian_evolution_noncommuting_stability_fintype F G s hf hg
  rw [abs_of_nonneg hs] at hh
  rw [linearRate,rotate_norm]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_mul_le F _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have h₂ := (norm_mul_le (F-G) _).trans
    (mul_le_mul_of_nonneg_left (identity_distance hg hs) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Uniform linearization with quadratic time dependence
and one factor of the generator difference. -/
theorem linear_bound (hf : F.IsHermitian) (hg : G.IsHermitian) (ht : 0 ≤ t) :
    ‖linearRest F G t‖ ≤ t^2*(‖F‖+‖G‖)*‖F-G‖ := by
  have h₀ : linearRest F G 0 = 0 := by simp [linearRest]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc (0:ℝ) t) => (linear_derivative F G s).hasDerivWithinAt)
    (C := t*(‖F‖+‖G‖)*‖F-G‖)
    (fun s (hs : s ∈ Ico (0:ℝ) t) =>
      (linear_rate hf hg hs.1).trans (by gcongr;exact hs.2.le)) t ⟨ht,le_rfl⟩
  rw [h₀,sub_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
