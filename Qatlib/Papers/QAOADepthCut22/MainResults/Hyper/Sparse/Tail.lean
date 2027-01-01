/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Projection
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Baseline
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Variance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A score threshold on the projected original strings

The event can refer to a different score that charges discarded clauses
adversarially. Only the score of the retained circuit enters the variance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Circuit Regular

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)
variable {X : Type} [Fintype X] [DecidableEq X] (ι : X ↪ V)

/-- If every string missing S has score below the displayed threshold,
the mean margin controls the full measured probability of missing S. -/
theorem lower_tail [Nonempty E] (hu : uniform H k) (hd : capped H D)
    (S : Finset (X → Bool)) {c δ ε : ℝ}
    (low : ∀ x, K.observe ι x ∉ S → K.tally H J x ≤ c * Fintype.card E)
    (hδ : 0 < δ) (hm : (c + δ) * Fintype.card E ≤ K.mean H J β γ)
    (hsize : (↑(((k+1)*(D+1))^(p+p+1)) : ℝ) < ε * δ^2 * Fintype.card E) :
    ∑ y ∈ Sᶜ, K.output H J β γ ι y < ε := by
  let P := K.law H J β γ
  let m : ℝ := Fintype.card E
  let μ := K.mean H J β γ
  have hn : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  rw [K.event]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (δ*m))
  calc
    _ = ∑ x with K.observe ι x ∈ Sᶜ, P x * (δ*m)^2 := Finset.sum_mul _ _ _
    _ ≤ ∑ x with K.observe ι x ∈ Sᶜ, P x * (K.tally H J x - μ)^2 := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_
        (probability_nonneg _ _ _ x)
      have h := low x (Finset.mem_compl.mp (Finset.mem_filter.mp hx).2)
      have h' : δ*m ≤ μ - K.tally H J x := by
        unfold μ m
        linarith only [h,hm]
      rw [show (K.tally H J x - μ)^2 = (μ - K.tally H J x)^2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg hδ.le hn.le) h' 2
    _ ≤ ∑ x, P x * (K.tally H J x - μ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (probability_nonneg _ _ _ x) (sq_nonneg _))
    _ ≤ m * ↑(((k+1)*(D+1))^(p+p+1)) := K.variance H J β γ hu hd
    _ < m * (ε * δ^2 * m) := mul_lt_mul_of_pos_left hsize hn
    _ = ε * (δ*m)^2 := by ring

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
