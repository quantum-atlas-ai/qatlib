/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SampleGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Instantaneous ordered projections for the continuous estimate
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- The moving spectral projection at one ordered level. -/
def line (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) := level (hk s) i

/-- The corresponding real energy presented as a complex
scalar for multiplication in the matrix algebra. -/
def energy (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) : ℂ :=
  (hk s).eigenvalues i

/-- The centered Hamiltonian annihilates the selected line. -/
def shifted (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) :=
  center (K s) (energy hk i s)

/-- Reduced resolvent of the instantaneous Hamiltonian,
expressed directly in its orthonormal spectral basis. -/
def resolvent (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) :=
  reduced (hk s).eigenvectorBasis (fun j => energy hk j s) i

/-- At a simple isolated level the moving projection and
resolvent satisfy the algebraic complementary identities. -/
theorem line_data (hk : ∀ s, (K s).IsHermitian)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g) :
    Complement (shifted hk i s) (line hk i s) (resolvent hk i s) g := by
  have hd : Diagonalizes (K s) (hk s).eigenvectorBasis (fun j => energy hk j s) :=
    hermitian_basis (hk s)
  apply complement_data hd hg
  intro j hj k hk'
  change g ≤ ‖energy hk k s - energy hk j s‖
  rw [energy,energy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hs j hj k hk'

/-- The moving line has trace one regardless of the phase
of its instantaneous eigenvector. -/
theorem trace_line (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s : ℝ) :
    trace (line hk i s) = 1 := by
  rw [line,level,region,spectralProjector,Finset.sum_singleton]
  apply (rank_density _).2
  exact (BornBridge.normalized_iff_norm_toEuclidean_fromVec _).mpr
    ((hk s).eigenvectorBasis.orthonormal.1 i)

/-- Ordered energy motion is bounded by the Hamiltonian
motion, without differentiability assumptions. -/
theorem energy_difference (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s t : ℝ) :
    ‖energy hk i t-energy hk i s‖ ≤ ‖K t-K s‖ := by
  rw [energy,energy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ordered_label _ _ _

/-- Centering at the moving energy costs at most a factor
of two in the perturbation bound. -/
theorem shifted_difference (hk : ∀ s, (K s).IsHermitian) (i : Fin D) (s t : ℝ) :
    ‖shifted hk i t-shifted hk i s‖ ≤ 2*‖K t-K s‖ := by
  simpa only [shifted,one_mul,mul_one] using centered_step (g := 1) (α := ‖K t-K s‖)
    (U := K t) (V := K s) (by simp) (by simpa using energy_difference hk i s t :
      ‖energy hk i t-energy hk i s‖ ≤ (1:ℝ)*‖K t-K s‖)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
