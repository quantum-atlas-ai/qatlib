/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Marked
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform states on arbitrary sets of vertices

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y : EuclideanSpace ℂ V}
variable {a b c E t γ δ ε : ℝ} {H : Matrix V V ℂ}

/-- Unnormalized indicator of a set of vertices. -/
def indicator (F : Finset V) : EuclideanSpace ℂ V := WithLp.toLp 2 (flag F)

/-- Normalized uniform state when the set is nonempty. -/
def uniform (F : Finset V) := (ρ F.card:ℂ) • indicator F

omit [Fintype V] in
/-- Indicator coordinates. -/
theorem ind_at (F : Finset V) (v : V) :
    indicator F v = if v ∈ F then 1 else 0 := rfl

omit [Fintype V] in
/-- The unnormalized state is a sum of single-vertex kets. -/
theorem sum_kets (F : Finset V) : indicator F = ∑ u ∈ F, ket u := by
  ext1 i
  simp [ind_at,ket_at]

/-- The squared norm of the indicator is the marked count. -/
theorem ind_norm_sq (F : Finset V) : ‖indicator F‖^2 = F.card := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ind_at,apply_ite norm,ite_pow]

/-- Norm of the counting vector. -/
theorem ind_norm (F : Finset V) : ‖indicator F‖ = Real.sqrt F.card := by
  rw [← ind_norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- Normalization by the exact set size. -/
theorem uniform_norm (h : 0 < F.card) : ‖uniform F‖ = 1 := by
  rw [uniform,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos h),
    ind_norm,ρ,inv_mul_cancel₀ (by positivity)]

/-- Action of the oracle on an indicator containing all the marked vertices. -/
theorem included {S : Finset V} (h : F ⊆ S) :
    op (oracle F) (indicator S) = indicator F := by
  ext1 i
  rw [oracle_at,ind_at,ind_at]
  by_cases hi : i ∈ F
  · simp [hi,h hi]
  · simp [hi]

/-- A uniform state confined to the marked event is measured with certainty. -/
theorem certain (h : 0 < F.card) : chance F (uniform F) = 1 := by
  have e : op (oracle F) (uniform F) = uniform F := by
    rw [uniform,map_smul,included (show F ⊆ F from le_rfl)]
  rw [chance_eq,e,uniform_norm h,one_pow]

omit [DecidableEq V] in
/-- All output probability is accounted for on a normalized state. -/
theorem total_chance (hx : ‖x‖ = 1) : chance Finset.univ x = 1 := by
  rw [chance,← EuclideanSpace.norm_sq_eq,hx,one_pow]

end Qatlib.Papers.WongMultimark16.Search.Physical
