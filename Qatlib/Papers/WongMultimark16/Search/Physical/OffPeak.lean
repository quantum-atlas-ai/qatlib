/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryProbability
public import Qatlib.Papers.WongMultimark16.Search.Physical.Contrast
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenstate trapping beyond the bounded tuning window

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {β r ω : ℝ}


/-- Use the signed root adding in magnitude to the bias. -/
def aligned (β c : ℝ) := if 0 ≤ bias β then frequency β c else -frequency β c

/-- The chosen branch always solves the quadratic. -/
theorem aligned_sq (hb : 0 < β) (c : ℝ) :
    aligned β c ^ 2 = (bias β)^2+β*c^2 := by
  unfold aligned
  split <;> simp [frequency_sq hb]

/-- The denominator is at least the absolute bias. -/
theorem aligned_large (β c : ℝ) : |bias β| ≤ |bias β+aligned β c| := by
  have hn : 0 ≤ frequency β c := Real.sqrt_nonneg _
  unfold aligned
  split
  next h => rw [abs_of_nonneg h,abs_of_nonneg (by linarith)]; linarith
  next h => rw [abs_of_neg (not_le.mp h),abs_of_neg (by linarith)]; linarith

/-- An exact eigenvector whose distance to the input tends to zero
as the scaled detuning tends to infinity. -/
theorem aligned_small (hb : 0 < β) (hc : 0 < c) :
    |scaledError β c| * |component β c (aligned β c)| ≤ 2 := by
  have he := congrArg abs (root_identities hb hc (aligned_sq hb c)).2
  rw [abs_mul,abs_of_pos hc] at he
  have hh := (mul_le_mul_of_nonneg_right (aligned_large β c) (abs_nonneg _)).trans he.le
  rw [bias,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  rw [scaledError,abs_div,abs_of_pos hc,div_mul_eq_mul_div,div_le_iff₀ hc]
  linarith

/-- Uniform in the entire real time axis: a single nearby eigenstate
bounds the distance to the initial ray. -/
theorem Binary.trapped (h : Binary H F x y E β c) (hh : H.IsHermitian)
    (hb : 0 < β) (hc : 0 < c) (t : ℝ) :
    |scaledError β c| *
      ‖walk H t x - phase (E+bias β-aligned β c) t • x‖ ≤ 4 := by
  let w := x + (component β c (aligned β c):ℂ) • y
  have he : walk H t w = phase (E+bias β-aligned β c) t • w :=
    eigen (h.signed hb hc (aligned_sq hb c)) t
  have ht := norm_sub_le_norm_sub_add_norm_sub (walk H t x) (walk H t w)
    (phase (E+bias β-aligned β c) t • x)
  rw [← map_sub,walk_norm hh,he,← smul_sub,phase_action,norm_sub_rev w x] at ht
  have hd : ‖x-w‖ = |component β c (aligned β c)| := by
    unfold w
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      h.2.2.2.2.2,mul_one]
  rw [hd] at ht
  refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_
  linarith [aligned_small hb hc]

end Qatlib.Papers.WongMultimark16.Search.Physical
