/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialActual
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-gap functional of equation (22) on a physical pulse path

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


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Actual expression (22) with the same positive gap lower bound at all parameters.
The inverse pulse duration is kept inside the weight. -/
def weight (F G : Matrix (Fin D) (Fin D) ℂ) (gap y s : ℝ) :=
  pathRate (slope F G y) (secondPath F G y) (fun _ => gap) s / y

/-- The value in (41) when (22) uses a fixed lower bound and M segments of duration y. -/
def objective (F G : Matrix (Fin D) (Fin D) ℂ) (M gap y : ℝ) :=
  pathBudget (M*y) (slope F G y) (secondPath F G y) (fun _ => gap)

/-- A path having the specified principal spectrum and any two valid derivatives
on the unit interval gives exactly the same value. -/
theorem common (hf : F.IsHermitian) (hg : G.IsHermitian) (hy : 0 < y)
    (hb : radius F G*y < 1/4) (he : EffectivePath F G y K)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt K (K₁ x) x ∧ HasDerivAt K₁ (K₂ x) x)
    (M gap : ℝ) : pathBudget (M*y) K₁ K₂ (fun _ => gap) = objective F G M gap y := by
  obtain ⟨h₁,h₂⟩ := derivatives hf hg hy hb he hd
  have hi : (∫ t in (0:ℝ)..1, pathRate K₁ K₂ (fun _ => gap) t) =
      ∫ t in (0:ℝ)..1, pathRate (slope F G y) (secondPath F G y) (fun _ => gap) t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [pathRate,pathRate,h₁ ht,h₂ ht]
  rw [objective,path_budget_eq,path_budget_eq,hi,h₁ (left_mem_Icc.mpr zero_le_one),
    h₁ (right_mem_Icc.mpr zero_le_one)]

/-- Integrability of the weight, before assuming any spectral gap on the path. -/
theorem continuous_weight (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (gap : ℝ) :
    ContinuousOn (weight F G gap y) (Icc 0 1) := by
  have hn (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    (neighbourhood hf hg hs hy hb).1.trans (by norm_num : (1:ℝ)/4 < 1)
  have h₁ : ContinuousOn (slope F G y) (Icc 0 1) := fun s hs =>
    (secondPath_rule (hn s hs)).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (secondPath F G y) (Icc 0 1) := fun s hs =>
    (second_continuous (hn s hs)).continuousWithinAt
  exact ((h₂.norm.div_const _).add
    ((continuousOn_const.mul (h₁.norm.pow 2)).div_const _)).div_const _

/-- Exact unit-interval decomposition after removing the segment prefactor. -/
theorem scaled (F G : Matrix (Fin D) (Fin D) ℂ) (hm : 0 < M) (gap y : ℝ) :
    M*objective F G M gap y =
      (‖slope F G y 0‖/y+‖slope F G y 1‖/y)/gap^2 +
      ∫ s in (0:ℝ)..1, weight F G gap y s := by
  unfold objective weight
  rw [path_budget_eq,intervalIntegral.integral_div]
  field_simp

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
