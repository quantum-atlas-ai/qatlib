/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinEcho
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small-step conditions at exact binary resolutions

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


/-- A fixed margin depending on the chosen segment prefactor. -/
def margin (K : ℝ) := 1/(16*K^2)

/-- Any sufficiently large prefactor works, and it can be increased arbitrarily. -/
theorem margin_range (hk : 100*cost ≤ K) : 0 < margin K ∧ margin K < 1/2 := by
  have hx : 1 ≤ K := by linarith only [hk,cost_bounds.1]
  have hp : 0 < K := by linarith
  unfold margin
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [one_le_pow₀ hx (n:=2)]

/-- The exact count relation gives two-sided information on the scaled step. -/
theorem step_square (hk : 100*cost ≤ K) (hm : 4 ≤ m) (ht : 1 ≤ t) (hu : t ≤ 4)
    (he : (L:ℝ)^2 = K^2*m) :
    16*margin K ≤ m*(t/(L:ℝ))^2 ∧ (m:ℝ)*(t/L*cost)^2 ≤ 1/400 := by
  have hp : 0 < (m:ℝ) := by positivity
  have hc : 0 < cost := by linarith only [cost_bounds.1]
  have hK : 0 < K := by linarith
  have hd : (m:ℝ)*(t/L)^2 = t^2/K^2 := by
    rw [div_pow,he]
    field_simp
  constructor
  · rw [hd,margin]
    field_simp
    linarith only [one_le_pow₀ ht (n:=2)]
  rw [mul_pow,← mul_assoc,hd]
  field_simp
  have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ t) hu 2)
    (sq_nonneg cost)
  linarith only [hq,pow_le_pow_left₀ (by positivity) hk 2,sq_nonneg cost]

/-- This schedule meets the original step and segment orders with a single
fixed layer list, one site and gap two. -/
theorem step_ok (hk : 100*cost ≤ K) (hm : 4 ≤ m) (ht : 1 ≤ t) (hu : t ≤ 4)
    (he : (L:ℝ)^2 = K^2*m) :
    0 < L ∧ (L:ℝ) ≤ K*stepsScale 1 t (1/m) 2 ∧
      0 < t/L ∧ (t/L)*cost ≤ 1/10 ∧ t/L ≤ stepSizeScale 1 t (1/m) 2 / (10*cost) := by
  have hp : 0 < (m:ℝ) := by positivity
  have hc : 0 < cost := by linarith only [cost_bounds.1]
  have hK : 0 < K := by linarith
  have hL : 0 < L := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,Nat.cast_zero,zero_pow (by decide)] at he
    exact (show 0 < K^2*m by positivity).ne he)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hd := (step_square hk hm ht hu he).2
  have hq := mul_le_mul_of_nonneg_right (show 1 ≤ (m:ℝ) by exact_mod_cast (by omega : 1 ≤ m))
    (sq_nonneg (t/L*cost))
  refine ⟨hL,?_,by positivity,?_,?_⟩
  · rw [stepsScale,one_mul,max_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),mul_one]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,he,Real.sq_sqrt (by positivity),div_div_eq_mul_div,div_one]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le (one_le_pow₀ ht)) (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hq,hd]
  rw [stepSizeScale,div_one,one_mul,min_eq_left (by norm_num : (1:ℝ) ≤ 2),mul_one,
    le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ ht',le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (m:ℝ)*(t/L*cost)^2 by positivity),hd]

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
