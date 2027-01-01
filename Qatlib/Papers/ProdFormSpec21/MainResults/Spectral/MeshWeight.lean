/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SignedCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact accumulation of the bracket coefficient on a right-endpoint mesh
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


/-- Sum of the leading weights over the first n right endpoints,
given by its closed form. -/
def sweepWeight (δ : ℝ) (M n : ℕ) :=
  δ^2*n*(n+1)*(3*(M:ℝ)-2*n-1)/(12*M^2)

/-- No commutator weight before the first cell. -/
theorem sweepWeight_zero (δ : ℝ) (M : ℕ) : sweepWeight δ M 0 = 0 := by
  simp [sweepWeight]

/-- The closed form accumulates exactly the weight of the next
physical right endpoint, including the final zero-weight sample. -/
theorem sweepWeight_next (δ : ℝ) (hm : 0 < M) (n : ℕ) :
    sweepWeight δ M (n+1) =
      sweepWeight δ M n + cellWeight δ (sampleAt M (n+1)) := by
  have : (M:ℝ) ≠ 0 := by positivity
  unfold sweepWeight cellWeight sampleAt
  push_cast
  field_simp
  ring

/-- Exact mean commutator weight for M right endpoints. -/
theorem sweepWeight_total (δ : ℝ) (hm : 0 < M) :
    sweepWeight δ M M = δ^2*((M:ℝ)^2-1)/(12*M) := by
  have : (M:ℝ) ≠ 0 := by positivity
  unfold sweepWeight
  field_simp
  ring

/-- The average weight is bounded below independently of the number
of samples, as soon as there is an interior mesh point. -/
theorem sweepWeight_lower (δ : ℝ) (hm : 2 ≤ M) :
    M*δ^2/16 ≤ sweepWeight δ M M := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hs : 0 ≤ (M:ℝ)^2-4 := by nlinarith
  rw [sweepWeight_total _ (by omega),le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg δ) hs]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
