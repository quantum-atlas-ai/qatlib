/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A branch-independent lower bound on every energy displacement

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

open Real

/-- A quadratic Lipschitz estimate near the origin with no inverse cosine. -/
theorem cosine_delta (x y : ℝ) :
    2*|cos x - cos y| ≤ |x+y| * |x-y| := by
  have ha := Real.abs_sin_le_abs (x := (x+y)/2)
  have hb := Real.abs_sin_le_abs (x := (x-y)/2)
  have hz : |(2:ℝ)| = 2 := by norm_num
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, hz]
  rw [abs_div, hz] at ha hb
  linarith only [mul_le_mul ha hb (abs_nonneg _) (by positivity)]

/-- The quartic discrepancy in the cosine forces at least a cubic discrepancy
in the phase, independently of any branch convention for the logarithm. -/
theorem angle_lower (hx : 0 < x) (hx' : x ≤ 1/4)
    (hy : (cos x)^2 ≤ cos y) :
    x^3/16 ≤ |y - Real.sqrt 2*x| := by
  let z := Real.sqrt 2*x
  have hq := quartic ⟨hx.le, hx'⟩
  have h₀ : x^4/8 ≤ |cos y - cos z| :=
    le_trans (hq.trans (sub_le_sub_right hy _)) (le_abs_self _)
  have ha : Real.sqrt 2 ≤ 3/2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : z ≤ 3/2*x := mul_le_mul_of_nonneg_right ha hx.le
  change x^3/16 ≤ |y-z|
  by_cases h : x ≤ |y-z|
  · refine le_trans ?_ h
    have h₁ : x^2 ≤ 1 := by nlinarith
    nlinarith only [hx, mul_le_mul_of_nonneg_left h₁ hx.le]
  have hv : |y+z| ≤ 4*x := by
    obtain ⟨hu, hw⟩ := abs_lt.mp (lt_of_not_ge h)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_of_mul_le_mul_left _ hx
  linarith only [h₀, cosine_delta y z, mul_le_mul_of_nonneg_right hv (abs_nonneg (y-z))]

/-- Convert the statement for angles into an energy error for a duration δ. -/
theorem energy_lower (hr : 0 < r) (hδ : 0 < δ) (hx : r*δ ≤ 1/4)
    (hy : (cos (r*δ))^2 ≤ cos (E*δ)) :
    (r:ℝ)^3*δ^2/16 ≤ |E - Real.sqrt 2*r| := by
  have h := angle_lower (by positivity) hx hy
  rw [show E*δ-Real.sqrt 2*(r*δ) = (E-Real.sqrt 2*r)*δ by ring,
    abs_mul, abs_of_pos hδ] at h
  apply le_of_mul_le_mul_right _ hδ
  linarith only [h]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
