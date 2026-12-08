/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CarlemanLin24.MainResults.TruncationLevel
public import Qatlib.Papers.CarlemanLin24.MainResults.Source.SourceModel
import Mathlib.Tactic.NormNum

/-! A consumer using the exact Carleman constants of [WuWangLi2024], Eq. (59). -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.CarlemanTruncation

open Qatlib.Papers.CarlemanLin24.MainResults.Source
open Qatlib.Papers.CarlemanLin24.MainResults

/-- Given the source's error envelope for the first block at each level, the
explicit integer keeps its ℓ₁ error within the requested tolerance. -/
theorem first_block_tolerance {n : ℕ}
    (W Winv : Matrix (Fin n) (Fin n) ℂ) (F2 : Matrix (Fin n) (PairIdx n) ℂ)
    (x : Vec n) (y : ℕ → Vec n) (Δ μ T δ : ℝ)
    (hΔ : 0 < Δ) (hμ : 0 ≤ μ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hr : convergenceRate W Winv F2 Δ μ < 1)
    (hbound : ∀ N : ℕ, 1 ≤ N → vecL1 (x - y N) ≤
      (N : ℝ) * errorConstant W Winv F2 μ * T * (convergenceRate W Winv F2 Δ μ) ^ (N - 1)) :
    let N := sufficientTruncation (errorConstant W Winv F2 μ) T (convergenceRate W Winv F2 Δ μ) δ
    1 ≤ N ∧ vecL1 (x - y N) ≤ δ := by
  dsimp only
  have hn {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
      0 ≤ matOneNorm M := NNReal.coe_nonneg _
  have hcond : 0 ≤ kappa1 W Winv := mul_nonneg (hn W) (hn Winv)
  have hconst : 0 ≤ errorConstant W Winv F2 μ :=
    mul_nonneg (mul_nonneg hcond (hn F2)) (sq_nonneg μ)
  have hr0 : 0 ≤ convergenceRate W Winv F2 Δ μ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hμ) hcond) (hn F2)) hΔ.le
  obtain ⟨hN, herr⟩ := sufficient_truncation_spec _ _ _ _ hconst hT hr0 hr hδ
  exact ⟨hN, (hbound _ hN).trans herr⟩

end QatlibTests.CarlemanTruncation
