/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The obstruction persists at the step size selected for phase estimation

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

/-- A common-duration pass of 1/L with a positive integer segment count
has a nonzero signal for every finite size. -/
theorem exact_unit_time (hL : 0 < L) (hd : DisjointGroups ends w gs)
    (he : productStep (1/L) (labelledLayers (bond σ) gs) =
      productStep (1/L) (labelledLayers (bond σ) (sweep n))) :
    n ≤ gs.length := by
  have ht : 1/(L:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hL
  exact exact_lower (by positivity) (ht.trans_lt (by linarith [Real.pi_gt_three])) hd he

/-- The coefficient of a square-root depth bound cannot be made uniform over
the length of the chain. -/
theorem large_chain (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, R*Real.sqrt (n+1:ℝ) < (n:ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2*R^2+1)
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  have ha := hn₀.trans_le (Nat.cast_le.mpr hn)
  have hp : 0 < (n:ℝ) := by nlinarith [sq_nonneg R]
  have he : R^2*((n:ℝ)+1) < (n:ℝ)^2 := by
    nlinarith only [ha, sq_nonneg R, mul_lt_mul_of_pos_right ha hp]
  have hq : (R*Real.sqrt (n+1:ℝ))^2 < (n:ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact he
  exact lt_of_pow_lt_pow_left₀ 2 hp.le hq

/-- Separation at one fixed time, uniform over all choices of control width. -/
theorem no_sqrt_pass (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (n+1) → Bool),
      ∀ w L : ℕ, 0 < L → ∀ gs : List (List (Fin n)), DisjointGroups ends w gs →
        productStep (1/L) (labelledLayers (bond σ) gs) =
          productStep (1/L) (labelledLayers (bond σ) (sweep n)) →
        R * Real.sqrt (n+1:ℝ) < (gs.length:ℝ) := by
  filter_upwards [large_chain R] with n hn
  intro D σ w L hL gs hd he
  exact hn.trans_le (Nat.cast_le.mpr (exact_unit_time hL hd he))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
