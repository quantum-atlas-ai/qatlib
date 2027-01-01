/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryEvolution
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Following a pair of approximate states at arbitrary times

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


/-- Resonant motion with its common phase included. -/
def rotation (E ω t : ℝ) (x y : EuclideanSpace ℂ V) :=
  phase E t • ((Real.cos (ω*t):ℂ) • x +
    ((Real.sin (ω*t):ℂ)*Complex.I) • y)

/-- The same two residuals control the entire transfer, including
intermediate times. -/
theorem rotation_bound (hh : H.IsHermitian) (ht : 0 ≤ t)
    (h₀ : ‖op H x - (E:ℂ) • x + (ω:ℂ) • y‖ ≤ ε)
    (h₁ : ‖op H y - (E:ℂ) • y + (ω:ℂ) • x‖ ≤ ε) :
    ‖walk H t x - rotation E ω t x y‖ ≤ 2*t*ε := by
  have hl : ‖op H (x+y) - ((E-ω:ℝ):ℂ) • (x+y)‖ ≤ ε+ε := by
    convert (norm_add_le _ _).trans (add_le_add h₀ h₁) using 2
    rw [map_add,Complex.ofReal_sub]
    module
  have hu : ‖op H (x-y) - ((E+ω:ℝ):ℂ) • (x-y)‖ ≤ ε+ε := by
    convert (norm_sub_le _ _).trans (add_le_add h₀ h₁) using 2
    rw [map_sub,Complex.ofReal_add]
    module
  have hp := approximate hh ht hl
  have hm := approximate hh ht hu
  rw [phase_lower] at hp
  rw [phase_upper] at hm
  have hz := (norm_add_le _ _).trans (add_le_add hp hm)
  have he : walk H t (x+y) -
      (phase E t*((Real.cos (ω*t):ℂ) + Real.sin (ω*t)*Complex.I)) • (x+y) +
      (walk H t (x-y) -
      (phase E t*((Real.cos (ω*t):ℂ) - Real.sin (ω*t)*Complex.I)) • (x-y)) =
      (2:ℂ) • (walk H t x - rotation E ω t x y) := by
    rw [map_add,map_sub,rotation]
    module
  rw [he,norm_smul,Complex.norm_ofNat] at hz
  linarith only [hz]

omit [DecidableEq V] in
/-- With the same phase convention the rotation is stable in both endpoints. -/
theorem rotation_change (hx : ‖x-u‖ ≤ a) (hy : ‖y-v‖ ≤ b) (E ω t : ℝ) :
    ‖rotation E ω t x y - rotation E ω t u v‖ ≤ a+b := by
  rw [rotation,rotation,← smul_sub,phase_action,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans hx
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans hy

omit [DecidableEq V] in
/-- The observed amplitude is sinusoidal up to the initial component
of the readout and the norm error of the evolution. -/
theorem rotation_read (hc : ∀ z, ‖T z‖ ≤ ‖z‖) (hz : ‖u-rotation E ω t x y‖ ≤ ε) :
    |‖T u‖ - |Real.sin (ω*t)| * ‖T y‖| ≤ ε + ‖T x‖ := by
  let z := (phase E t * ((Real.sin (ω*t):ℂ)*Complex.I)) • T y
  have he : ‖z‖ = |Real.sin (ω*t)| * ‖T y‖ := by
    dsimp only [z]
    rw [norm_smul,norm_mul,phase_norm,one_mul,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [← he]
  refine (abs_norm_sub_norm_le _ _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (T (rotation E ω t x y)) _).trans
      (add_le_add ?_ ?_))
  · rw [← map_sub]
    exact (hc _).trans hz
  dsimp only [z]
  rw [rotation,map_smul,map_add,map_smul,map_smul,smul_add,mul_smul (phase E t),
    add_sub_cancel_right,phase_action,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

end Qatlib.Papers.WongMultimark16.Search.Physical
