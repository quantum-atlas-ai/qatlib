/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingWindow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The effective potential in the scaled weight variable

The spin convention and the kinetic normalization are those of
Eq. (23). Reflection of the weight gives an exact cubic factorization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- Kinetic part of the potential as a function of the weight fraction. -/
def K (u : ℝ) := 2-4*√(u*(1-u))

/-- Potential in Eq. (23) under the change u=(1−cos θ)/2. -/
def V (q : ℕ) (s u : ℝ) := (1-s)*K u+s*gSym q u

/-- Weight-space minimizer on the physical interval. -/
def Best (q : ℕ) (s u : ℝ) := u ∈ Set.Icc (0:ℝ) 1 ∧
  ∀ v ∈ Set.Icc (0:ℝ) 1, V q s u ≤ V q s v

/-- Reflection threshold for the transverse part of the potential. -/
def ridge (q : ℕ) := 2-4*√(1/(3*(q:ℝ)-2))

private theorem root_four : √(4:ℝ) = 2 := by
  rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]

/-- Exact change from weight back to a polar angle. -/
theorem angle (q : ℕ) (s : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    effectivePotential q (arccos (1-2*u)) s = V q s u := by
  have hc : 1-2*u ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hh : √(1-(1-2*u)^2) = 2*√(u*(1-u)) := by
    rw [show 1-(1-2*u)^2 = 4*(u*(1-u)) by ring,sqrt_mul (by norm_num),root_four]
  rw [effectivePotential,sin_arccos,cos_arccos hc.1 hc.2,hh,
    show 1/2*(1-(1-2*u))=u by ring,V,K]
  ring

/-- The kinetic term vanishes at the central layer. -/
theorem middle : K (1/2) = 0 := by norm_num [K,Real.sqrt_div,root_four]

/-- The central layer is the unique zero of the nonnegative kinetic term. -/
theorem K_pos (hu : u ≠ 1/2) : 0 < K u := by
  have h : u*(1-u) < (1/2:ℝ)^2 := by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hu)]
  have hh := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/2)).mpr h
  unfold K
  linarith only [hh]

/-- Range of the kinetic term. -/
theorem K_range (u : ℝ) : K u ∈ Set.Icc (0:ℝ) 2 := by
  constructor
  · rcases eq_or_ne u (1/2) with h|h
    · rw [h,middle]
    exact (K_pos h).le
  · unfold K
    linarith only [sqrt_nonneg (u*(1-u))]

/-- Kinetic cost does not change under reflection. -/
theorem reflect_K (u : ℝ) : K (1-u) = K u := by
  rw [K,K,sub_sub_cancel,mul_comm (1-u)]

/-- Exact reflection identity for every triple penalty. -/
theorem reflect_cost (q : ℕ) (u : ℝ) :
    gSym q u - gSym q (1-u) =
      4/3*(2*u-1)*(1-(3*(q:ℝ)-2)*(u*(1-u))) := by
  unfold gSym
  ring

/-- Reflection identity for the whole potential. -/
theorem reflect (q : ℕ) (s u : ℝ) :
    V q s u - V q s (1-u) =
      s*(4/3*(2*u-1)*(1-(3*(q:ℝ)-2)*(u*(1-u)))) := by
  rw [V,V,reflect_K,← reflect_cost]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
