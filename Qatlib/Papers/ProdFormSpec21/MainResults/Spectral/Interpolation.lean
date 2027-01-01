/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AffineSecond
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PulseSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact and split right-endpoint samples of the linear drive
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


/-- Linear interpolation between the endpoint Hamiltonians. -/
def drive (F G : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) := F+s•(G-F)

/-- Right-endpoint sample at n/M, including the unused
initial point n=0 for the analysis of the starting line. -/
def sampleAt (M n : ℕ) := (n:ℝ)/M

/-- The right endpoints are separated by exactly one mesh
spacing. -/
theorem sample_next (M n : ℕ) : sampleAt M (n+1) = sampleAt M n + 1/(M:ℝ) := by
  simp [sampleAt,add_div]

/-- Relevant sample parameters lie in the unit interval. -/
theorem sample_interval (hm : 0 < M) (hn : n ≤ M) :
    0 ≤ sampleAt M n ∧ sampleAt M n ≤ 1 := by
  unfold sampleAt
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hn)⟩

/-- The interpolation remains Hermitian at every real
parameter, including all right endpoints. -/
theorem drive_hermitian (hf : F.IsHermitian) (hg : G.IsHermitian) (s : ℝ) :
    (drive F G s).IsHermitian :=
  hf.add ((hg.sub hf).smul (show IsSelfAdjoint s from rfl))

/-- The affine path has a controlled generator norm on the
whole unit interval. -/
theorem drive_norm (F G : Matrix (Fin D) (Fin D) ℂ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖drive F G s‖ ≤ ‖F‖ + ‖F-G‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) hs'

/-- Every generator increment is exactly the same matrix,
including for noncommuting endpoints. -/
theorem drive_increment (F G : Matrix (Fin D) (Fin D) ℂ) (M n : ℕ) :
    drive F G (sampleAt M (n+1))-drive F G (sampleAt M n) = (1/(M:ℝ))•(G-F) := by
  rw [sample_next,drive,drive,add_smul]
  abel

/-- The norm of the generator increment is the endpoint
distance divided by the number of segments. -/
theorem drive_distance (F G : Matrix (Fin D) (Fin D) ℂ) (M n : ℕ) :
    ‖drive F G (sampleAt M (n+1))-drive F G (sampleAt M n)‖ = 1/(M:ℝ)*‖F-G‖ := by
  rw [drive_increment,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_sub_rev]

/-- Exact exponential in each discretization cell of (23). -/
def exactStep (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M n : ℕ) :=
  HamiltonianEvolution (drive F G (sampleAt M n)) δ

/-- Trotterized cell of (25)–(26) with the initial pulse
on the left and the final pulse on the right. -/
def splitStep (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M n : ℕ) :=
  pulse F G δ (δ*sampleAt M n)

/-- Explicit two-exponential identity in the matrix order
printed in equation (26). -/
theorem split_step_eq (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M n : ℕ) :
    splitStep F G δ M n =
      HamiltonianEvolution F (δ*(1-sampleAt M n)) *
        HamiltonianEvolution G (δ*sampleAt M n) := by
  rw [splitStep,pulse,mul_sub,mul_one]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
