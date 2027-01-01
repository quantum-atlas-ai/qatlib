/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Rows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplitude transferred to an initially empty coordinate

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- The two phases differ by the sine factor even in the presence of
the common energy shift. -/
theorem phase_difference (t E : ℝ) :
    rotate t (E-1) - rotate t (E+1) = 2 * rotate t E * (Real.sin t:ℂ) * Complex.I := by
  unfold rotate
  rw [show -Complex.I * (t:ℂ) * ((E-1:ℝ):ℂ) =
    -Complex.I * t * E + t * Complex.I by push_cast; ring,
    show -Complex.I * (t:ℂ) * ((E+1:ℝ):ℂ) =
    -Complex.I * t * E + (- (t:ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- The transfer coefficient in one exact pulse. -/
theorem advance (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (t : ℝ)
    (h : v x = 0) :
    (HamiltonianEvolution (bond σ i) t *ᵥ v) x =
      rotate t (price σ i x) * (Real.sin t:ℂ) * Complex.I * v (swapBits σ i x) := by
  have hp := plus_action σ i t v x
  have hm := minus_action σ i t v x
  dsimp only at hp hm
  rw [h, zero_add] at hp
  rw [h, zero_sub, mul_neg] at hm
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul, ← add_zero ((HamiltonianEvolution (bond σ i) t *ᵥ v) x +
    (HamiltonianEvolution (bond σ i) t *ᵥ v) x)]
  calc
    _ = (rotate t (price σ i x-1) - rotate t (price σ i x+1)) *
        v (swapBits σ i x) := by
          rw [sub_mul, ← hp]
          linear_combination hm
    _ = _ := by rw [phase_difference]; ring

/-- There is no falloff threshold in exact synthesis. Positive durations less
than π transfer a nonzero fraction of every nonzero input amplitude. -/
theorem advance_norm (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (ht : 0 < t)
    (hu : t < Real.pi) (h : v x = 0) :
    ‖(HamiltonianEvolution (bond σ i) t *ᵥ v) x‖ =
      Real.sin t * ‖v (swapBits σ i x)‖ := by
  have hh (E : ℝ) : ‖rotate t E‖ = 1 := by
    rw [rotate, Complex.norm_exp]
    simp
  rw [advance σ i t h]
  rw [norm_mul, norm_mul, norm_mul, hh, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht hu), one_mul, mul_one]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
