/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time scale and the integer number of product steps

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

/-- Evolution duration chosen so that the dimensionless target phase
stays fixed while the precision improves. -/
def duration (r : ℕ) := 1/(4*(r:ℝ))

/-- The phase of the true level is the same at every positive size. -/
theorem target_phase (hr : 0 < r) : duration r * target r = Real.sqrt 2/4 := by
  unfold duration target
  field_simp

/-- Choosing r as a power of two gives exactly the binary phase resolution. -/
theorem binary (n : ℕ) : duration (2^n) = 1/(2^(n+2):ℝ) := by
  unfold duration
  push_cast
  rw [pow_add, mul_comm _ (2^2:ℝ)]
  norm_num

/-- The input always lies in the short-step range, even for one segment. -/
theorem short (hr : 0 < r) (hL : 0 < L) :
    0 < duration r/L ∧ r*(duration r/L) ≤ 1/4 := by
  unfold duration
  constructor
  · positivity
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  field_simp
  linarith

/-- At the true time and resolution, the expression in (39) remains
between two and three when the gap lower bound is 1/4. -/
theorem scale_bounds (hr : 0 < r) :
    2 ≤ stepsScale (size r) (duration r) (duration r) (1/4) ∧
      stepsScale (size r) (duration r) (duration r) (1/4) ≤ 3 := by
  have hp : 0 < duration r := by unfold duration; positivity
  have he : (duration r)^3/duration r = (duration r)^2 := by field_simp
  rw [stepsScale, he, Real.sqrt_sq hp.le, show max 1 (1/(1/4:ℝ)) = 4 by norm_num]
  obtain ⟨hl,hu⟩ := size_bounds hr
  unfold duration
  constructor <;> field_simp <;> linarith

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
