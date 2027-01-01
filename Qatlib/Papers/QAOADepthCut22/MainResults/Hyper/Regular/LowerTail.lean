/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower-tail estimate at fixed depth

For a positive margin above the desired score fraction, the Born
mass falling short can be made smaller than any given budget by
increasing the number of clauses, with the depth held fixed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Circuit

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (H : E → Finset V) (J : E → Bool)

/-- Classical assignments satisfying at least a specified fraction. -/
def high (c : ℝ) : Finset (V → Bool) :=
  Finset.univ.filter fun x => c * Fintype.card E ≤ score H J x

/-- Membership is a deterministic condition on the signed clauses. -/
theorem mem_high {c : ℝ} {x : V → Bool} :
    x ∈ high H J c ↔ c * Fintype.card E ≤ score H J x := by
  simp [high]

variable [DecidableEq E] [Nonempty E] {p k D : ℕ} (β γ : Fin p → ℝ) {H}

/-- Explicit Chebyshev bound for the actual output distribution.
The right side can be chosen smaller than the reciprocal number
of graph samples needed for a fixed-depth interpolation. -/
theorem lower_tail (hu : uniform H k) (hd : regular H D) {c δ ε : ℝ}
    (hdlt : 0 < δ) (hm : c + δ ≤ fraction H J D β γ)
    (hs : (↑(((k+1)*(D+1))^(p+p+1)) : ℝ) < ε * δ^2 * Fintype.card E) :
    ∑ x ∈ (high H J c)ᶜ, probability β γ (cost H J D) x < ε := by
  let w := probability β γ (cost H J D)
  let m : ℝ := Fintype.card E
  let μ := ∑ x, w x * score H J x
  have hn : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : (c+δ)*m ≤ μ := (le_div_iff₀ hn).mp hm
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (δ*m))
  calc
    _ = ∑ x ∈ (high H J c)ᶜ, w x * (δ*m)^2 := Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ (high H J c)ᶜ, w x * (score H J x - μ)^2 := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_
        (probability_nonneg _ _ _ x)
      have hx' : score H J x < c*m :=
        lt_of_not_ge ((Finset.mem_compl.mp hx) ∘ (mem_high H J).mpr)
      rw [show (score H J x - μ)^2 = (μ - score H J x)^2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg hdlt.le hn.le) (by linarith) 2
    _ ≤ ∑ x, w x * (score H J x - μ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (probability_nonneg _ _ _ x) (sq_nonneg _))
    _ ≤ m * ↑(((k+1)*(D+1))^(p+p+1)) := score_variance β γ J hu hd
    _ < m * (ε * δ^2 * m) := mul_lt_mul_of_pos_left hs hn
    _ = ε * (δ*m)^2 := by ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
