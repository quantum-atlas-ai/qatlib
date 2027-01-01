/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the minimizing angles from the quadratic lower bound

For Eq. (45), equality fixes the sum and product of the cotangents.
This determines the physical angles up to exchange. Boundary points
with a vanishing half-angle sine are included in the comparison.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation

open Real

/-- A global minimizing pair of real angles. -/
def Minimum (s α θ : ℝ) : Prop :=
  ∀ a b : ℝ, bushPotential α θ s ≤ bushPotential a b s

/-- A pair of equations for the mixed products, avoiding division. -/
def Match (u v α θ : ℝ) : Prop :=
  cross α θ = u*base α θ ∧ pair α θ = v*base α θ

/-- The proposed angles attain the given sum and product. -/
theorem match_angles (x y : ℝ) : Match (x+y) (x*y) (angle x) (angle y) := by
  unfold Match cross pair base
  rw [angle_ratio,angle_ratio]
  constructor <;> ring

private theorem ratios {A B C D x y : ℝ}
    (h : A*D+B*C = (x+y)*(B*D)) (k : A*C = x*y*(B*D)) (hne : B*D ≠ 0) :
    A=x*B ∧ C=y*D ∨ A=y*B ∧ C=x*D := by
  have hb := left_ne_zero_of_mul hne
  have hd := right_ne_zero_of_mul hne
  have ht : (A-x*B)*(A-y*B)*D = 0 := by
    calc
      _ = A*(A*D + B*C - (x+y)*(B*D)) - B*(A*C - x*y*(B*D)) := by ring
      _ = 0 := by rw [h,k]; ring
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hd) with e|e
  · left
    refine ⟨sub_eq_zero.mp e,mul_left_cancel₀ hb ?_⟩
    rw [sub_eq_zero.mp e] at h
    linarith
  · right
    refine ⟨sub_eq_zero.mp e,mul_left_cancel₀ hb ?_⟩
    rw [sub_eq_zero.mp e] at h
    linarith

/-- The two assignments, in either order, are the only possibilities
in the polar square used for Figure 8. -/
theorem match_iff {α θ : ℝ} (ha : α ∈ Set.Icc (0:ℝ) π) (hb : θ ∈ Set.Icc (0:ℝ) π)
    (x y : ℝ) :
    Match (x+y) (x*y) α θ ↔
      (α=angle x ∧ θ=angle y) ∨ (α=angle y ∧ θ=angle x) := by
  constructor
  · intro h
    have hn : base α θ ≠ 0 := by
      intro e
      have hy := circle α θ
      norm_num [h.1,h.2,e] at hy
    rcases ratios h.1 h.2 hn with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Or.inl ⟨angle_unique ha hx,angle_unique hb hy⟩
    · exact Or.inr ⟨angle_unique ha hx,angle_unique hb hy⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact match_angles x y
    · rw [add_comm x y,mul_comm x y]
      exact match_angles y x

/-- A quadratic lower bound and the exact conditions for attaining it. -/
def Sharp (t r u v : ℝ) : Prop :=
  ∀ α θ : ℝ,
    0 ≤ residual r t (pair α θ) (base α θ) (cross α θ) ∧
      (residual r t (pair α θ) (base α θ) (cross α θ) = 0 ↔ Match u v α θ)

/-- A sharp residual yields the complete minimizer set. -/
theorem minimum_iff {s r x y : ℝ} (hs : s < 1)
    (hr : Sharp (s/(1-s)) r (x+y) (x*y)) (α θ : ℝ) :
    Minimum s α θ ↔ Match (x+y) (x*y) α θ := by
  have hp : 0 < 2*(1-s) := mul_pos zero_lt_two (sub_pos.mpr hs)
  have h (a b : ℝ) : 2*(1-s)*(1-r) ≤ bushPotential a b s := by
    rw [← sub_nonneg,reduction hs]
    exact mul_nonneg hp.le (hr a b).1
  have e (a b : ℝ) : bushPotential a b s = 2*(1-s)*(1-r) ↔ Match (x+y) (x*y) a b := by
    rw [← sub_eq_zero,reduction hs,mul_eq_zero,or_iff_right hp.ne',(hr a b).2]
  constructor
  · intro hh
    apply (e α θ).mp
    exact le_antisymm ((hh (angle x) (angle y)).trans_eq ((e _ _).mpr (match_angles x y))) (h α θ)
  · intro hh a b
    rw [(e α θ).mpr hh]
    exact h a b

end Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation
