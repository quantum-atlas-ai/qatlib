/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SweepBound
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Derivative of the physical interpolation in equation (26)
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


/-- Two-pulse product of total duration δ. At s in [0,δ],
the rightmost pulse has duration s. -/
def pulse (F G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :=
  HamiltonianEvolution F (δ-s) * HamiltonianEvolution G s

/-- Rate of change with respect to the duration transferred
from the first generator to the second. -/
def pulseRate (F G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :=
  rotate (HamiltonianEvolution F (δ-s)*(G-F)*HamiltonianEvolution G s)

/-- The rate of a fixed-generator exponential can equally
be written with the generator on the right. -/
theorem generator_right (F : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    HasDerivAt (HamiltonianEvolution F) (rotate (HamiltonianEvolution F s * F)) s := by
  rw [generator_path]
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (rotate F) s
  simpa only [rotate,Matrix.mul_smul] using! h

/-- The two-pulse product differentiates exactly to a
unitary sandwich of the endpoint difference. -/
theorem pulse_derivative (F G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :
    HasDerivAt (pulse F G δ) (pulseRate F G δ s) s := by
  have h₁ := (generator_right F (δ-s)).comp_const_sub δ s
  convert! h₁.mul (generator_derivative G s) using 1
  rw [pulseRate,neg_mul,rotate_mul,rotate,rotate,rotate,Matrix.mul_smul,← smul_neg,
    ← smul_add]
  congr 1
  noncomm_ring

/-- The two unitaries preserve the norm in the rate
formula. No commutator expansion is needed. -/
theorem pulse_rate_norm (hf : F.IsHermitian) (hg : G.IsHermitian) (δ s : ℝ) :
    ‖pulseRate F G δ s‖ = ‖F-G‖ := by
  rw [pulseRate,rotate_norm,
    CStarRing.norm_mul_mem_unitary _ (hamiltonianEvolution_unitary hg s),
    CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary hf (δ-s)),norm_sub_rev]

/-- A physical pulse product is unitary for any real
subdivision, in particular for every sampling point. -/
theorem pulse_unitary (hf : F.IsHermitian) (hg : G.IsHermitian) (δ s : ℝ) :
    pulse F G δ s ∈ unitaryGroup (Fin D) ℂ :=
  Submonoid.mul_mem _ (hamiltonianEvolution_unitary hf _) (hamiltonianEvolution_unitary hg _)

/-- The first finite difference of the actual pulse path
is linear in the endpoint distance. -/
theorem pulse_first (hf : F.IsHermitian) (hg : G.IsHermitian) (δ s : ℝ) (hh : 0 ≤ h) :
    ‖pulse F G δ (s+h)-pulse F G δ s‖ ≤ h*‖F-G‖ := by
  have hs : s ≤ s+h := le_add_of_nonneg_right hh
  have hh' := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc s (s+h)) => (pulse_derivative F G δ u).hasDerivWithinAt)
    (C := ‖F-G‖) (fun u _ => (pulse_rate_norm hf hg δ u).le) (s+h) ⟨hs,le_rfl⟩
  exact hh'.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
