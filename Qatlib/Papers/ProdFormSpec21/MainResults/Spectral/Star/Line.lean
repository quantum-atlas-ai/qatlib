/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Deficit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simplicity of the star's upper spectral endpoint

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

/-- Every nonzero eigenvector in the top window has exactly the stated energy. -/
theorem top_value (hr : 0 < r) (he : total σ *ᵥ f = (E:ℂ) • f)
    (hn : target r-1/4 ≤ E) (hf : ∃ u, f u ≠ 0) : E = target r := by
  obtain ⟨u, hu⟩ := hf
  have hx := square_energy he hu
  have hm : u = empty σ ∨ u = flip σ (empty σ) := by
    by_contra! h
    exact hu (isolated_support hr he hn h.1 h.2)
  have hs : E^2 = (target r)^2 := by
    rw [hx, target_sq, two_mul]
    rcases hm with rfl|rfl <;> simp only [count_flip, full]
  have hp : 1 ≤ target r :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num)) (by exact_mod_cast hr)
  nlinarith only [hp, hn, hs]

/-- Within the distinguished sector the first eigenvalue equation determines
the second amplitude from the first. -/
theorem top_ratio (hr : 0 < r) (he : total σ *ᵥ f = (target r:ℂ) • f) :
    f (flip σ (empty σ)) = f (empty σ) * ((Real.sqrt 2:ℂ)-1) := by
  have h := congrFun he (empty σ)
  have hs : sign σ (empty σ) = 1 := by simp [sign, empty]
  rw [total_action, Pi.smul_apply, smul_eq_mul, full, full, hs, target] at h
  push_cast at h
  apply mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)
  linear_combination h

/-- The full top eigenspace has dimension one. -/
theorem top_line (hr : 0 < r) (he : total σ *ᵥ f = (target r:ℂ) • f) :
    f = f (empty σ) • peak σ := by
  funext u
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : u = empty σ
  · rw [ha, peak_empty, mul_one]
  by_cases hb : u = flip σ (empty σ)
  · rw [hb, peak_other, top_ratio hr he]
  rw [isolated_support hr he (by linarith) ha hb, (peak_off ha hb).1, mul_zero]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
