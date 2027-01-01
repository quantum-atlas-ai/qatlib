/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SevenMatrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact signed eigenvectors and branch correspondence of Figure 7a

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {a b c t σ : ℝ} {j : Fin 2}

namespace Seven

/-- The coefficient of |a⟩ when |b⟩ has coefficient one. -/
def ratio (m : ℕ) (γ σ : ℝ) := (1+4*γ-m*γ+σ)/(2*edge m γ)

/-- The red coefficient with a positive root corresponds to the lower energy. -/
def branch (m : ℕ) (γ σ : ℝ) := (-1-m*γ-σ)/2

/-- The same discriminant is obtained directly from the displayed color matrix. -/
theorem discriminant (hm : 3 ≤ m) (hg : 0 < γ) :
    (gap m 2 γ)^2 = (1+4*γ-m*γ)^2 + 4*(edge m γ)^2 := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  rw [gap,Real.sq_sqrt (by positivity),edge,mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr hn))]
  push_cast
  ring

/-- Both of the displayed coordinates satisfy their respective equations. -/
theorem roots (hm : 3 ≤ m) (hg : 0 < γ) (he : σ^2 = (gap m 2 γ)^2) :
    op (matrix m γ) (column (ratio m γ σ)) = (branch m γ σ:ℂ) • column (ratio m γ σ) := by
  have hn : 2 < (m:ℝ) := by exact_mod_cast (show 2 < m by omega)
  have hp : 0 < edge m γ :=
    mul_pos hg (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hn)))
  rw [discriminant hm hg] at he
  rw [column_iff,ratio,branch]
  constructor
  · field_simp
    linear_combination he
  · field_simp
    ring

/-- The exact eigenstates of the finite matrix are not the equal-weight
sums or differences of red and blue at rate 1/M. -/
theorem unequal (hm : 3 ≤ m) (ha : a^2 = 1) (b : ℝ) :
    op (matrix m (1/m)) (column a) ≠ (b:ℂ) • column a := by
  intro he
  obtain ⟨h₀,h₁⟩ := (column_iff _ _ _ _).mp he
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : (-2*(1/m:ℝ)-1) = -(1/m:ℝ)*((m:ℝ)-2) := by
    linear_combination a*h₀ - h₁ - (-2*(1/m:ℝ)-1-b)*ha
  field_simp at hs
  linarith

/-- The two energies at the critical rate, in increasing order. -/
theorem at_resonance (hm : 3 ≤ m) :
    branch m (1/m) (gap m 2 (1/m)) = -1 - lastCoupling m 2 ∧
    branch m (1/m) (-gap m 2 (1/m)) = -1 + lastCoupling m 2 ∧
    branch m (1/m) (gap m 2 (1/m)) < branch m (1/m) (-gap m 2 (1/m)) := by
  have hn : 0 < m := by omega
  have hc := (overlap_range (by decide : 0 < 2) (show 2 < m by omega)).1
  rw [gap_critical hn]
  unfold branch
  rw [mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0)]
  exact ⟨by ring,by ring,by linarith⟩

end Seven

end Qatlib.Papers.WongMultimark16.Search.Physical
