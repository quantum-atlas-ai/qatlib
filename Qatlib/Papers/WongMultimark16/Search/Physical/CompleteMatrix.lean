/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact loopless complete-graph matrix in Equation (1)

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

/-- Multiplication by the all-ones matrix on one uniform color. -/
theorem ones_color (F : Finset (Fin n)) :
    op (allOnes n) (uniform F) = (Real.sqrt F.card:ℂ) • indicator Finset.univ := by
  ext1 i
  rw [sum_all,uniform]
  have hr : (F.card:ℂ)*ρ F.card = Real.sqrt F.card := by exact_mod_cast size_rho F.card
  simp [ind_at,hr]

/-- Matrix of the original search in the order red, blue. -/
def reduced (n k : ℕ) (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := ((Real.sqrt ((k:ℝ)*(n-k)):ℂ))
  !![(γ:ℂ)*(1-k)-1, -(γ:ℂ)*r; -(γ:ℂ)*r, (γ:ℂ)*(1-((n:ℂ)-k))]

/-- The two columns of the stated matrix are the exact physical actions. -/
theorem columns (hk : 0 < F.card) (hc : F.card < n) (γ : ℝ) (j : Fin 2) :
    op (search F γ) (basis F j) =
      reduced n F.card γ 0 j • uniform F + reduced n F.card γ 1 j • uniform Fᶜ := by
  have hs : (Real.sqrt F.card:ℂ)^2 = F.card := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ F.card by positivity)
  have ht : (Real.sqrt ((n:ℝ)-F.card):ℂ)^2 = (n:ℂ)-F.card := by
    have he : (F.card:ℝ) ≤ n := by exact_mod_cast hc.le
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr he)
  fin_cases j
  · change op (search F γ) (uniform F) = _
    rw [act,keep,ones_color,partition hk hc,Finset.card_compl,Fintype.card_fin,
      Nat.cast_sub hc.le,smul_add,← mul_smul,← sq,hs]
    simp [reduced,Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) F.card)]
    module
  · change op (search F γ) (uniform Fᶜ) = _
    rw [act,clear,ones_color,partition hk hc,Finset.card_compl,Fintype.card_fin,
      Nat.cast_sub hc.le,smul_add,← mul_smul _ _ (uniform Fᶜ),← sq,ht]
    simp [reduced,Real.sqrt_mul (Nat.cast_nonneg (α := ℝ) F.card)]
    module

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
