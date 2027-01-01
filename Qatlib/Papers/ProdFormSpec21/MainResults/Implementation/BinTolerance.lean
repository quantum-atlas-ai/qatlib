/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An effective phase within tolerance on the opposite side of the midpoint

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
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


namespace TrueBin

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K C R : ℝ}
open Filter
variable {c d β φ : ℝ} {h₀ : ℕ}


/-- The scaled bias is small enough for (36), but larger than the margin used
to choose a true nearest bin. -/
theorem error_budget (hk : 100*cost ≤ K) (hm : 4 ≤ m) (ht : 1 ≤ t) (hu : t ≤ 4)
    (he : (L:ℝ)^2 = K^2*m)
    (hl : (t/L)^2 ≤ 1-E) (hb : 1-E ≤ 10*(t/L*cost)^2) :
    16*margin K ≤ (m:ℝ)*t*(1-E) ∧ (m:ℝ)*t*(1-E) < 1 ∧ t*|E-1| < 1/(m:ℝ) := by
  obtain ⟨h₁,h₂⟩ := step_square hk hm ht hu he
  have hp : 0 ≤ 1-E := (sq_nonneg _).trans hl
  have hn : 0 < (m:ℝ) := by positivity
  have hv : (m:ℝ)*t*(1-E) < 1 := by
    have hh := mul_le_mul_of_nonneg_left hb hn.le
    linarith only [h₂,hh,mul_le_mul_of_nonneg_right hu (mul_nonneg hn.le hp)]
  refine ⟨?_,hv,?_⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_left hl hn.le,
      mul_le_mul_of_nonneg_right ht (mul_nonneg hn.le hp)]
  rw [abs_sub_comm,abs_of_nonneg hp,lt_div_iff₀' hn,← mul_assoc]
  exact hv

/-- The unmatched input weight goes to zero along this sequence. -/
theorem small_defect (hk : 100*cost ≤ K) (hm : 4 ≤ m) (ht : 1 ≤ t) (hu : t ≤ 4)
    (he : (L:ℝ)^2 = K^2*m) :
    (t/(L:ℝ)*cost)^2 ≤ 1/(m:ℝ) := by
  rw [le_div_iff₀' (by positivity)]
  exact (step_square hk hm ht hu he).2.trans (by norm_num)

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
