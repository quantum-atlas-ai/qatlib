/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two splittings of the perturbative three-state model

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {N k l m b x y z r γ : ℝ}

/-- Combined leading and first-order model used before the respective
two-dimensional compressions in both cases. -/
def model (N k l m γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,-γ*k/Real.sqrt N,-γ*Real.sqrt k;
     -γ*k/Real.sqrt N,-γ*k,0;
     -γ*Real.sqrt k,0,-γ*(l-m)]

/-- The main term of Case 1. -/
def denseLead (k l m γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![-1,-γ*k,-γ*(l-m)]

/-- The main term of Case 2 retains the edge to the third coordinate. -/
def sparseLead (k l m γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1,0,-γ*Real.sqrt k;0,-γ*k,0;-γ*Real.sqrt k,0,-γ*(l-m)]

/-- The coupling between w and r retained in the first correction. -/
def principal (N k γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-γ*k/Real.sqrt N) • !![0,1,0;1,0,0;0,0,0]

/-- The w to e₃ term in the two approximations. -/
def other (k γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-γ*Real.sqrt k) • !![0,0,1;0,0,0;1,0,0]

/-- Regrouping the *same* three by three model gives the two
perturbation problems. -/
theorem splits (N k l m γ : ℝ) :
    model N k l m γ = denseLead k l m γ + (principal N k γ + other k γ) ∧
    model N k l m γ = sparseLead k l m γ + principal N k γ := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [model,denseLead,sparseLead,principal,other]

/-- Dense limiting unmarked energy is degenerate with the mark, and the
third coordinate has the stated leading energy. -/
theorem dense_degeneracy (hk : 0 < k) (l m : ℝ) :
    denseLead k l m (gammaC1 k) = diagonal ![-1,-1,-(gammaC1 k)*(l-m)] := by
  rw [denseLead,neg_mul,show gammaC1 k*k = 1 by unfold gammaC1; field_simp]

/-- The w,r compression gives the inverse square root of the order. -/
theorem dense_pair (hk : 0 < k) (N l m : ℝ) :
    (model N k l m (gammaC1 k)).submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc =
      !![-1,-1/Real.sqrt N;-1/Real.sqrt N,-1] := by
  have he : -(gammaC1 k)*k = -1 := by unfold gammaC1;field_simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model,Matrix.submatrix_apply,he]

/-- A direct test of the two different scales in the text on page three. -/
theorem scale_error (hN : 1 < N) :
    -1/Real.sqrt N ≠ -1/N ∧
      (2/N) * (Real.pi/2 * Real.sqrt N) < Real.pi := by
  have h : 0 < N := by linarith
  have h₁ : 1 < Real.sqrt N := by nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg N]
  have h₂ : Real.sqrt N < N := by nlinarith [Real.sq_sqrt h.le]
  constructor
  · exact ne_of_lt ((div_lt_div_iff₀ (by positivity) h).mpr (by linarith))
  field_simp
  linarith only [h₂]

/-- With equal neighbor and nonneighbor populations the omitted ratio
at the w,e₃ entry is a constant factor, even in the large-size limit. -/
theorem dense_factor (hk : 0 < k) (l m : ℝ) :
    (rotated k k l m (gammaC1 k) 0 2)^2 =
      (model (2*k+1) k l m (gammaC1 k) 0 2)^2 / 2 ∧
    (2*k+1) * (model (2*k+1) k l m (gammaC1 k) 0 2)^2 ≥ 2 := by
  simp [rotated,transformed,central,model,gammaC1]
  constructor <;> simp only [div_pow,mul_pow,inv_pow,Real.sq_sqrt hk.le,
    Real.sq_sqrt (by positivity : 0 ≤ k+k)] <;> field_simp <;> linarith

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
