/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteGraph
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-dimensional orthonormal color basis on the complete graph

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

/-- The marked and complementary uniform vectors. -/
def basis (F : Finset (Fin n)) : Fin 2 → EuclideanSpace ℂ (Fin n) :=
  ![uniform F,uniform Fᶜ]

/-- The two-dimensional search plane in the original Hilbert space. -/
def plane (F : Finset (Fin n)) := Submodule.span ℂ (Set.range (basis F))

/-- The complement has no marked component. -/
theorem clear (F : Finset (Fin n)) : op (oracle F) (uniform Fᶜ) = 0 := by
  ext1 i
  by_cases hi : i ∈ F <;> simp [oracle_at,uniform,ind_at,hi]

/-- The full marked component is unchanged by projection. -/
theorem keep (F : Finset (Fin n)) : op (oracle F) (uniform F) = uniform F := by
  rw [uniform,map_smul,included (show F ⊆ F from le_rfl)]

/-- The two color classes are orthogonal. -/
theorem orthogonal (F : Finset (Fin n)) : ⟪uniform F,uniform Fᶜ⟫_ℂ = 0 := by
  rw [← keep F,test_hermitian (oracle_hermitian F),clear,inner_zero_right]

/-- The physical span really has dimension two for 0 < k < N. -/
theorem dimension (hk : 0 < F.card) (hc : F.card < n) : Module.finrank ℂ (plane F) = 2 := by
  have h₀ : uniform F ≠ 0 := norm_pos_iff.mp (by rw [uniform_norm hk]; exact one_pos)
  have hp : 0 < Fᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  have hi : LinearIndependent ℂ (basis F) := by
    rw [linearIndependent_fin2]
    refine ⟨norm_pos_iff.mp ?_,?_⟩
    · change 0 < ‖uniform Fᶜ‖
      rw [uniform_norm hp]
      exact one_pos
    intro a he
    change a • uniform Fᶜ = uniform F at he
    have ht := congrArg (op (oracle F)) he
    rw [map_smul,clear,smul_zero,keep] at ht
    exact h₀ ht.symm
  rw [plane,finrank_span_eq_card hi,Fintype.card_fin]

/-- Normalize a counting vector by its own size. -/
theorem recover (hk : 0 < F.card) :
    (Real.sqrt F.card:ℂ) • uniform F = indicator F := by
  rw [uniform,← mul_smul,← Complex.ofReal_mul,sqrt_rho hk,Complex.ofReal_one,one_smul]

/-- The two counting vectors partition the physical population. -/
theorem partition (hk : 0 < F.card) (hc : F.card < n) :
    indicator (Finset.univ : Finset (Fin n)) =
      (Real.sqrt F.card:ℂ) • uniform F + (Real.sqrt Fᶜ.card:ℂ) • uniform Fᶜ := by
  have hp : 0 < Fᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  rw [recover hk,recover hp]
  ext1 i
  by_cases hi : i ∈ F <;> simp [ind_at,hi]

/-- The exact initial state in the two normalized colors. -/
theorem input (hk : 0 < F.card) (hc : F.card < n) :
    start n = (lastCoupling n F.card:ℂ) • uniform F +
      (lastCoupling n (n-F.card):ℂ) • uniform Fᶜ := by
  rw [start,uniform,Finset.card_univ,Fintype.card_fin,partition hk hc,
    Finset.card_compl,Fintype.card_fin]
  unfold lastCoupling
  push_cast [Nat.cast_sub hc.le]
  module

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
