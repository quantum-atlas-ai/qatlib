/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict uniqueness of a closest bin inside the half-mesh interval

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


/-- Two different labels cannot both be within a half mesh if one inequality is strict. -/
theorem unique (hm : 0 < m) {z : Fin m}
    (hz : bhmt11CircleDist ((z.val:ℝ)/m) φ < 1/(2*(m:ℝ)))
    (a : Fin m) (ha : bhmt11CircleDist ((a.val:ℝ)/m) φ ≤ 1/(2*(m:ℝ))) : a = z := by
  by_contra hn
  have hl := bhmt_phase_estimation_theorem11_lift_spacing m φ a z hn
  have hu := abs_sub_le (bhmt_phase_estimation_theorem11_lift m φ a:ℝ) ((m:ℝ)*φ)
    (bhmt_phase_estimation_theorem11_lift m φ z)
  rw [abs_sub_comm ((m:ℝ)*φ),← bhmt_phase_estimation_theorem11_scaled_distance m φ hm a,
    ← bhmt_phase_estimation_theorem11_scaled_distance m φ hm z] at hu
  have hp : 0 < (m:ℝ) := by positivity
  rw [lt_div_iff₀ (by positivity)] at hz
  rw [le_div_iff₀ (by positivity)] at ha
  linarith only [hu,hl,hz,ha]

/-- The middle of a binary grid of at least four points is a physical label. -/
theorem middle (n : ℕ) :
    ∃ z : Fin (2^(2*(n+1))), (z.val:ℝ)/(2^(2*(n+1)):ℕ)=1/2 := by
  have h : (2:ℕ)^(2*(n+1)) = 2^(2*n+1)*2 := by
    rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ]
  have hp := Nat.two_pow_pos (2*n+1)
  refine ⟨⟨2^(2*n+1),by omega⟩,?_⟩
  change ((2^(2*n+1):ℕ):ℝ)/(2^(2*(n+1)):ℕ)=1/2
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

/-- The number of segments is an exact integer multiple of the square root of the grid size. -/
theorem count_relation (n k : ℕ) :
    ((k*2^(n+1):ℕ):ℝ)^2 = (k:ℝ)^2*((2^(2*(n+1)):ℕ):ℝ) := by
  push_cast
  rw [mul_pow,Nat.mul_comm 2 (n+1),pow_mul]

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
