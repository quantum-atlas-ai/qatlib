/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Pulse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Centered second differences of noncommuting Hamiltonian exponentials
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
open Set
open scoped Topology


/-- A centered difference expressed through a common
initial generator H on the left side of each pulse pair. -/
def centeredPulse (F H G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :=
  (pulse H F δ s-pulse H H δ s)-(pulse H H δ s-pulse H G δ s)

/-- The interpolation between neighboring generators has
a cancellation before the rate is estimated in norm. -/
theorem centered_derivative (he : F-H = H-G) (δ s : ℝ) :
    HasDerivAt (centeredPulse F H G δ)
      (rotate (HamiltonianEvolution H (δ-s)*(F-H)*
        (HamiltonianEvolution F s-HamiltonianEvolution G s))) s := by
  have h := ((pulse_derivative H F δ s).sub (pulse_derivative H H δ s)).sub
    ((pulse_derivative H H δ s).sub (pulse_derivative H G δ s))
  convert! h using 1
  simp only [pulseRate,← rotate_sub,he]
  congr 1
  noncomm_ring

/-- Norm of the centered rate on a time interval. -/
theorem centered_rate (hf : F.IsHermitian) (hh : H.IsHermitian) (hg : G.IsHermitian)
    (δ : ℝ) (hs : 0 ≤ s) :
    ‖rotate (HamiltonianEvolution H (δ-s)*(F-H)*
      (HamiltonianEvolution F s-HamiltonianEvolution G s))‖ ≤ ‖F-H‖*(s*‖F-G‖) := by
  have ha := hermitian_evolution_noncommuting_stability_fintype F G s hf hg
  rw [abs_of_nonneg hs] at ha
  rw [rotate_norm]
  exact mul_bound (CStarRing.norm_mem_unitary_mul _
    (hamiltonianEvolution_unitary hh (δ-s))).le ha

/-- The second finite difference of exact exponentials at
three evenly spaced Hermitian generators is quadratic in
both time and generator spacing. -/
theorem affine_second (hf : F.IsHermitian) (hh : H.IsHermitian) (hg : G.IsHermitian)
    (he : F-H = H-G) (hδ : 0 ≤ δ) :
    ‖(HamiltonianEvolution F δ-HamiltonianEvolution H δ) -
      (HamiltonianEvolution H δ-HamiltonianEvolution G δ)‖ ≤ 2*δ^2*‖F-H‖^2 := by
  have h₀ : centeredPulse F H G δ 0 = 0 := by simp [centeredPulse,pulse]
  have h₁ : centeredPulse F H G δ δ = (HamiltonianEvolution F δ-HamiltonianEvolution H δ) -
      (HamiltonianEvolution H δ-HamiltonianEvolution G δ) := by simp [centeredPulse,pulse]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc (0:ℝ) δ) => (centered_derivative he δ s).hasDerivWithinAt)
    (C := ‖F-H‖*(δ*‖F-G‖))
    (fun s (hs : s ∈ Ico (0:ℝ) δ) =>
      (centered_rate hf hh hg δ hs.1).trans (by gcongr;exact hs.2.le)) δ ⟨hδ,le_rfl⟩
  rw [h₀,h₁,sub_zero,sub_zero] at hb
  have hd : ‖F-G‖ ≤ 2*‖F-H‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub F H G
    rw [← he] at h
    linarith only [h]
  exact hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd hδ) (norm_nonneg _)) hδ).trans_eq (by ring))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
