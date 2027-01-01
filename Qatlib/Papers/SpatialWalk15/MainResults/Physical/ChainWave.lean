/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BrightDark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact endpoint amplitude and its square

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay move_weight stay_bound oscillation)

/-- Coefficients of the two-direction exchange in real trigonometric form. -/
theorem two_phases (a t : ℝ) :
    stay a t = (Real.cos (a*t):ℂ) ∧ move a t = (Real.sin (a*t):ℂ) * Complex.I := by
  have h₁ : phase (-a) t = Complex.exp (((a*t:ℝ):ℂ)*Complex.I) := by
    rw [phase,Complex.ofReal_neg,Complex.ofReal_mul]
    congr 1
    ring
  have h₂ : phase a t = Complex.exp (-((a*t:ℝ):ℂ)*Complex.I) := by
    rw [phase,Complex.ofReal_mul]
    congr 1
    ring
  simp only [stay,move,h₁,h₂,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_cos,Complex.ofReal_sin]
  constructor <;> ring

/-- Signed endpoint amplitude after removal of the common phase. -/
theorem opposite (a t : ℝ) :
    (stay (Real.sqrt 2*a) t - 1)/2 = -((Real.sin (Real.sqrt 2*a*t/2)^2:ℝ):ℂ) := by
  let θ := Real.sqrt 2*a*t
  have he : Real.cos θ = 1 - 2*Real.sin (θ/2)^2 := by
    have hc := Real.cos_two_mul' (θ/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
    linarith [Real.sin_sq_add_cos_sq (θ/2)]
  rw [(two_phases _ _).1,he,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  unfold θ
  ring

/-- Magnitude of each endpoint coefficient is at most one. -/
theorem endpoint_bounds (a t : ℝ) :
    ‖(stay a t+1)/2‖ ≤ 1 ∧ ‖(stay a t-1)/2‖ ≤ 1 := by
  rw [norm_div,norm_div,Complex.norm_two]
  have hs := stay_bound a t
  constructor <;> linarith [norm_one (α := ℂ),norm_add_le (stay a t) 1,norm_sub_le (stay a t) 1]

/-- The middle coefficient is bounded by one. -/
theorem middle_bound (a t : ℝ) : ‖move a t*(Real.sqrt 2:ℂ)/2‖ ≤ 1 := by
  rw [norm_div,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have he := mul_le_mul (move_bound a t)
    (show Real.sqrt 2 ≤ 2 by rw [Real.sqrt_le_iff]; norm_num)
    (Real.sqrt_nonneg _) zero_le_one
  linarith

omit [Fintype V] [DecidableEq V] in
/-- At the peak the excitation reaches the receiver with sign minus
in the shifted frame. -/
theorem triple_peak (x z y : EuclideanSpace ℂ V) (he : Real.sqrt 2*a*t = Real.pi) :
    tripleWave x z y a t = -y := by
  rw [tripleWave,(two_phases _ _).1,(two_phases _ _).2,he,Real.cos_pi,Real.sin_pi,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero]
  module

omit [DecidableEq V] in
/-- In an orthonormal triple only the receiver coefficient survives
the final projection. -/
theorem triple_end (hy : ‖y‖ = 1) (hx : ⟪y,x⟫_ℂ = 0) (hz : ⟪y,z⟫_ℂ = 0) (a t : ℝ) :
    ⟪y,tripleWave x z y a t⟫_ℂ = -((Real.sin (Real.sqrt 2*a*t/2)^2:ℝ):ℂ) := by
  rw [tripleWave,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right,hx,hz,unit_inner hy,mul_zero,mul_zero,mul_one,zero_add,add_zero,opposite]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
