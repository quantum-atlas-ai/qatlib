/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Constraint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The excluded boundary of the scalar estimate in Appendix F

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


namespace Timing

open Set Filter
open scoped Topology
variable {M d c b J H : ℝ}


/-- Coefficient of T in the strict constraint of Proposition 1. -/
def rate (F G : Matrix (Fin D) (Fin D) ℂ) := ‖F‖+3*‖F-G‖/2

/-- Supremal time at a given number of subdivisions. -/
def edge (F G : Matrix (Fin D) (Fin D) ℂ) (M : ℝ) := M/(4*rate F G)

/-- Right-hand contribution inside the square at the excluded endpoint. -/
def part (F G : Matrix (Fin D) (Fin D) ℂ) := 3*‖pfComm F G‖/(8*rate F G)

/-- Boundary value times the subdivision count. -/
def price (F G : Matrix (Fin D) (Fin D) ℂ) (gap : ℝ) :=
  4*rate F G*(‖F-G‖ + part F G)^2/gap^3

/-- The scalar function used for the unconstrained calculation of (48). -/
def proxy (F G : Matrix (Fin D) (Fin D) ℂ) (M gap t : ℝ) :=
  errorBound ‖F-G‖ ‖pfComm F G‖ M gap t

/-- The domain excludes both zero and the upper endpoint. -/
def allowed (F G : Matrix (Fin D) (Fin D) ℂ) (M : ℝ) :=
  {t : ℝ | 0 < t ∧ rate F G*t < M/4}

/-- Strict positivity even for commuting distinct endpoints. -/
theorem rate_pos (h : F ≠ G) : 0 < rate F G := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold rate
  positivity

/-- The time constraint defines precisely this open interval. -/
theorem interval (h : F ≠ G) : allowed F G M = Ioo 0 (edge F G M) := by
  have hp := rate_pos h
  ext t
  rw [allowed,mem_ofPred_eq,mem_Ioo,edge,lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨ht,hb⟩ <;> exact ⟨ht,by linarith only [hb]⟩

/-- Positive boundary price for a distinct pair and positive gap. -/
theorem price_pos (h : F ≠ G) (hg : 0 < gap) : 0 < price F G gap := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hp := rate_pos h
  unfold price part
  positivity

/-- Evaluation at the boundary gives the exact scale including its constant. -/
theorem evaluate (h : F ≠ G) (hm : 0 < M) :
    proxy F G M gap (edge F G M) = price F G gap / M := by
  have hp := rate_pos h
  rw [proxy,errorBound,depthBound,price,part,edge,
    show 3*‖pfComm F G‖*(M/(4*rate F G))/(2*M) = 3*‖pfComm F G‖/(8*rate F G)
      by field_simp;ring]
  by_cases hg : gap = 0
  · simp [hg]
  field_simp

/-- Every admissible time has cost strictly greater than the stated lower envelope. -/
theorem above (h : F ≠ G) (hm : 0 < M) (hg : 0 < gap) (ht : t ∈ allowed F G M) :
    price F G gap/M < proxy F G M gap t := by
  rw [interval h] at ht
  rw [← evaluate h hm]
  apply physical_decrease hm hg h ht.1 ht.2
  change rate F G * (M/(4*rate F G)) ≤ M/4
  have hp := rate_pos h
  exact le_of_eq (by field_simp)

end Timing

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
