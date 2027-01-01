/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real diagonal operators and their support and commutation laws

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Real entries on the diagonal give a Hermitian matrix. -/
theorem data_hermitian (f : Fin D → ℝ) : (data f).IsHermitian := by
  rw [IsHermitian]
  ext i j
  by_cases h : i=j
  · subst j
    simp [data_entry]
  simp [data_entry,h,Ne.symm h]

/-- Transpose symmetry, separately from Hermiticity. -/
theorem data_symm (f : Fin D → ℝ) : (data f).IsSymm := isSymm_diagonal _

/-- Pairwise commutation also holds for diagonal terms on overlapping supports. -/
theorem data_commute (f g : Fin D → ℝ) : Commute (data f) (data g) := by
  show Matrix.diagonal (fun i => (f i:ℂ)) * Matrix.diagonal (fun i => (g i:ℂ)) = _
  change _ = Matrix.diagonal (fun i => (g i:ℂ)) * Matrix.diagonal (fun i => (f i:ℂ))
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

/-- Evaluation at an outside site cannot distinguish words agreeing on this support. -/
theorem data_local {f : Fin D → ℝ} {S : Finset (Fin (size a + 1))}
    (h : ∀ p q, (∀ j ∈ S, ρ p j = ρ q j) → f p = f q) : LocalOn ρ S (data f) := by
  apply OneSite.support
  exact fun p q he => congrArg Complex.ofReal (h p q he)

/-- No spectator-only diagonal term interferes with a centre operation. -/
theorem centre_commute (ρ : Fin D ≃ (Fin (size a + 1) → Bool))
    (f : (Fin (size a) → Bool) → ℝ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (data (fun i => f (word ρ i))) (OneSite.place ρ 0 U) := by
  apply OneSite.outside
  intro i l he
  have hh : word ρ i = word ρ l := funext fun j => he _ j.succ_ne_zero
  simp only [hh]

/-- Constant diagonal contributions implement genuine identity terms. -/
theorem data_const (x : ℝ) : data (fun _ : Fin D => x) = x • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  ext i l
  by_cases h : i=l
  · subst l
    simp [data_entry,Complex.real_smul]
  simp [data_entry,h]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
