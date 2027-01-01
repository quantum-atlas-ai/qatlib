/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.UniformColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two nonzero input coordinates in the second basis

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

/-- Exact amplitude of the uniform unmarked component. -/
def weight (n : ℕ) := Real.sqrt ((n.choose 3:ℝ)-1) * ρ (n.choose 3)

/-- Only the marked coordinate and r are needed in the second basis. -/
def pair (n : ℕ) : EuclideanSpace ℂ (Fin 4) :=
  (ρ (n.choose 3):ℂ) • ket 0 + (weight n:ℂ) • ket 1

/-- The first column of the orthogonal matrix is exactly the marked direction. -/
theorem frame_mark (x : ℝ) : frame x (ket 0) = ket 0 := by
  ext i
  rw [frame,Layers.point,ket_at]
  fin_cases i <;> simp [cx,sourceBasis,basisMatrix]

/-- The second column consists of the uniform unmarked amplitudes. -/
theorem frame_uniform (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    frame n (pair n) = Layers.input w := by
  rw [pair,map_add,map_smul,map_smul,frame_mark]
  ext i
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,ket_at,frame,Layers.point]
  change (ρ (n.choose 3):ℂ) * _ + (weight n:ℂ) * (sourceBasis n i 1:ℂ) =
    (Real.sqrt (Layers.size w i):ℂ) * (ρ (n.choose 3):ℂ)
  by_cases hi : i = 0
  · subst i
    simp [Layers.size_zero,sourceBasis,basisMatrix]
  rw [ite_eq_right hi,mul_zero,zero_add,weight,Complex.ofReal_mul,
    ← uniform_component hn w i hi,Complex.ofReal_mul]
  ring

/-- Injectivity of the complex change of coordinates follows from the left inverse. -/
theorem frame_injective (hn : 6 ≤ n) : Function.Injective (frame n) := by
  have h : cx (sourceBasis n).transpose * cx (sourceBasis n) = 1 := by
    rw [← cx_mul,sourceBasis_orthogonal (by exact_mod_cast hn),cx_one]
  have hi (x : EuclideanSpace ℂ (Fin 4)) :
      op (cx (sourceBasis n).transpose) (frame n x) = x := by
    have he := congrArg (fun M => op M x) h
    rw [map_mul,map_one] at he
    exact he
  exact Function.LeftInverse.injective hi

/-- The actual input, transformed using the transpose, equals the two-component formula. -/
theorem prepared_eq (hn : 6 ≤ n) (w : JohnsonVertex n 3) : prepared w = pair n :=
  frame_injective hn ((synthesis hn w).trans (frame_uniform hn w).symm)

/-- The squared magnitude of the coefficient on r is exactly 1−1/N. -/
theorem weight_sq (hn : 6 ≤ n) : (weight n)^2 = 1 - 1/(n.choose 3:ℝ) := by
  have hp := count_pos (n:=n) (by omega)
  rw [weight,mul_pow,Real.sq_sqrt (rest_pos hn).le,rho_sq]
  field_simp

/-- Difference between the coefficient on r and unity. -/
theorem weight_error (hn : 6 ≤ n) : |weight n - 1| ≤ (ρ (n.choose 3))^2 := by
  have h₀ := rho_pos (m:=n.choose 3) (Nat.choose_pos (by omega))
  have h₁ : 0 ≤ weight n := by unfold weight; positivity
  have he := weight_sq hn
  rw [rho_sq, abs_le]
  have hp := count_pos (n:=n) (by omega)
  have hx : 0 < 1/(n.choose 3:ℝ) := by positivity
  have hm : weight n ≤ 1 := by nlinarith only [he,hx,sq_nonneg (weight n-1)]
  constructor
  · nlinarith only [he,mul_nonneg h₁ (sub_nonneg.mpr hm)]
  linarith

/-- A physical norm estimate for replacing the uniform input by r. -/
theorem input_error (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖prepared w - ket 1‖ ≤ 2*ρ (n.choose 3) := by
  have hp := Nat.choose_pos (show 3 ≤ n by omega)
  have he : prepared w - ket 1 =
      (ρ (n.choose 3):ℂ) • ket (0:Fin 4) + ((weight n-1:ℝ):ℂ) • ket 1 := by
    rw [prepared_eq hn,pair,Complex.ofReal_sub,Complex.ofReal_one]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,ket_norm,ket_norm,mul_one,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rho_pos hp)]
  nlinarith only [weight_error hn,mul_nonneg (rho_pos hp).le (sub_nonneg.mpr (rho_le hp))]

/-- A four-state evolution independent of the mark, with the entire
finite input and the uncropped rotated matrix. -/
theorem pair_experiment (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    hit w γ t = ‖walk (cx (changed γ n)) t (pair n) 0‖^2 := by
  rw [changed_hit hn,prepared_eq hn]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
