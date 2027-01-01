/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.CompleteKinetic
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HighSites
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A dimension-independent lower bound on the complete-graph spectral gap

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- The high-site part of a trial vector on the complement of the optimum. -/
def rest (u : V → ℝ) (y : V) (i : V) := if i=y then 0 else u i

/-- Splitting off a single coordinate in a finite sum. -/
theorem split_sum (u : V → ℝ) (y : V) : ∑ i, u i = u y + ∑ i, rest u y i := by
  have he (i : V) : u i = (if i=y then u y else 0)+rest u y i := by
    by_cases h : i=y <;> simp [rest,h]
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_add_distrib]
  simp

/-- The same decomposition for squared amplitudes. -/
theorem split_mass (u : V → ℝ) (y : V) :
    u ⬝ᵥ u = u y^2+∑ i, rest u y i^2 := by
  simp only [dotProduct,← sq]
  rw [split_sum (fun i => u i^2) y]
  simp [rest,ite_pow]

/-- Cauchy on the high sites leaves the low coordinate with a constant coefficient. -/
theorem collective (u : V → ℝ) (y : V) :
    (∑ i, u i)^2 ≤ 2*(u y)^2+2*Fintype.card V*∑ i, rest u y i^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := rest u y)
  rw [Finset.card_univ] at h
  rw [split_sum u y]
  nlinarith [sq_nonneg (u y-∑ i, rest u y i)]

/-- On the target complement the only remaining cheap coordinate has energy one. -/
theorem diagonal_split (hxy : x ≠ y) (hu : u x = 0) (a : ℝ) :
    ∑ i, heights x y a i*u i^2 = u y^2+a*∑ i, rest u y i^2 := by
  have he (i : V) : heights x y a i*u i^2 =
      (if i=y then u y^2 else 0)+a*rest u y i^2 := by
    by_cases hi : i = x
    · subst i
      simp [heights,rest,hu,hxy]
    by_cases hj : i = y
    · subst i
      simp [heights,rest,hxy.symm]
    simp [heights,hi,hj,rest]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]

/-- A scalar form estimate for the last quarter of the path. -/
theorem final_quarter (N a U B r s : ℝ) (hN : 1 ≤ N) (hA : 8*N^2 ≤ a)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hr : r ≤ 2*U+2*N*B) (hs : s ∈ Icc (3/4:ℝ) 1) :
    ((1-s)*(N-1)+1/2)*(U+B) ≤ (1-s)*(N*(U+B)-r)+s*(U+a*B) := by
  have hm : 1/2 ≤ s*a-(1-s)*2*N := by
    have ha : 4*N ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ha (by linarith [hs.1] : 0 ≤ s),
      mul_le_mul_of_nonneg_right hs.1 (by linarith : 0 ≤ N)]
  have hx := mul_le_mul_of_nonneg_right hm hB
  have hy := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs.2)
  have hz := mul_le_mul_of_nonneg_right hs.1 hU
  linarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr hs.2) hB]

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
