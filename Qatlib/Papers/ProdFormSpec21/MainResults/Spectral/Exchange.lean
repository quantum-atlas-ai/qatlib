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
# The second-order remainder in commuting an exponential past a matrix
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

/-- Remainder after removing the first-order generator
commutator from a single physical exchange. -/
def exchangeRest (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :=
  pfComm (HamiltonianEvolution F s) G - s • rotate (pfComm F G)

/-- Derivative of the remainder, in a form in which every
term has at least one factor vanishing at zero. -/
theorem exchange_derivative (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    HasDerivAt (exchangeRest F G)
      (rotate (F*pfComm (HamiltonianEvolution F s) G +
        pfComm F G*(HamiltonianEvolution F s - 1))) s := by
  have h := generator_derivative F s
  have h₁ := ((h.mul_const G).sub (h.const_mul G)).sub
    ((hasDerivAt_id' s).smul_const (rotate (pfComm F G)))
  convert! h₁ using 1
  simp only [one_smul,rotate,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  congr 1
  unfold pfComm
  noncomm_ring

/-- Pointwise derivative control from the physical exchange
and the distance to the identity. -/
theorem exchange_rate (hf : F.IsHermitian) (G : Matrix (Fin D) (Fin D) ℂ)
    (hs : 0 ≤ s) :
    ‖rotate (F*pfComm (HamiltonianEvolution F s) G +
        pfComm F G*(HamiltonianEvolution F s - 1))‖ ≤ 2*s*‖F‖*‖pfComm F G‖ := by
  rw [rotate_norm]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_mul_le F _).trans
    (mul_le_mul_of_nonneg_left (exchange hf hs G) (norm_nonneg _))
  have h₂ := (norm_mul_le (pfComm F G) _).trans
    (mul_le_mul_of_nonneg_left (identity_distance hf hs) (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- A genuine second-order expansion in norm, with an explicit
coefficient proportional to the commutator norm. -/
theorem exchange_second (hf : F.IsHermitian) (ht : 0 ≤ t)
    (G : Matrix (Fin D) (Fin D) ℂ) :
    ‖exchangeRest F G t‖ ≤ 2*t^2*‖F‖*‖pfComm F G‖ := by
  have h₀ : exchangeRest F G 0 = 0 := by simp [exchangeRest,pfComm]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc (0:ℝ) t) => (exchange_derivative F G s).hasDerivWithinAt)
    (C := 2*t*‖F‖*‖pfComm F G‖)
    (fun s (hs : s ∈ Ico (0:ℝ) t) =>
      (exchange_rate hf G hs.1).trans (by gcongr; exact hs.2.le)) t ⟨ht,le_rfl⟩
  rw [h₀,sub_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
