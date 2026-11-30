/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetric learning-graph stages

A stage transition accounts for a path of single-coordinate arcs, with one flow value and
one weight repeated along the path. Every positive input spreads a unit of flow uniformly
over the same number of transitions, though the support can depend on the input.
The bound uses a single choice of weights for the entire stage, as in
[Belovs2012], Theorem 6. See [the preprint](https://arxiv.org/abs/1205.1534v2).
-/

set_option autoImplicit false

namespace Qatlib.Concepts.LearningGraphs.FlowComplexity

variable {E X : Type*} [Fintype E]

/-- Negative cost of a stage with a constant weight per arc and variable transition lengths. -/
noncomputable def stageNegativeCost (len : E → ℕ) (w : ℝ) : ℝ :=
  ∑ e, (len e : ℝ) * w

/-- Positive cost with one flow value per transition, repeated along each of its arcs. -/
noncomputable def stagePositiveCost (len : E → ℕ) (w : ℝ) (p : E → ℝ) : ℝ :=
  ∑ e, (len e : ℝ) * (p e ^ 2 / w)

/-- The ratio of all stage transitions to the number used by a positive input. -/
noncomputable def speciality (E : Type*) [Fintype E] (used : ℕ) : ℝ :=
  (Fintype.card E : ℝ) / used

/-- Uniformly routing one unit over equally many transitions for every input permits
a common weight with both costs at most length times square root of speciality. -/
theorem exists_weight_stage_cost_le [Nonempty X] (len : E → ℕ) (L k : ℕ) (hk : 0 < k)
    (support : X → Finset E) (hcard : ∀ x, (support x).card = k)
    (hlen : ∀ e, len e ≤ L) :
    ∃ w : ℝ, 0 < w ∧
      stageNegativeCost len w ≤ (L : ℝ) * Real.sqrt (speciality E k) ∧
      ∀ x, stagePositiveCost len w
        (open Classical in fun e => if e ∈ support x then (k : ℝ)⁻¹ else 0) ≤
          (L : ℝ) * Real.sqrt (speciality E k) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : 0 < Fintype.card E :=
    hk.trans_le (by simpa [hcard] using (support (Classical.arbitrary X)).card_le_univ)
  let s := Real.sqrt (speciality E k)
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos (by exact_mod_cast hN) hk')
  have hs2 : s ^ 2 = speciality E k := Real.sq_sqrt (div_nonneg (by positivity) hk'.le)
  let w := ((k : ℝ) * s)⁻¹
  have hw : 0 < w := inv_pos.mpr (mul_pos hk' hs)
  have hneg : (Fintype.card E : ℝ) * w = s := by
    have h := (eq_div_iff hk'.ne').mp hs2
    change (Fintype.card E : ℝ) * ((k : ℝ) * s)⁻¹ = s
    rw [← h]
    field_simp
  have hpos : (k : ℝ)⁻¹ / w = s := by
    dsimp [w]
    field_simp
  refine ⟨w, hw, ?_, ?_⟩
  · calc
      stageNegativeCost len w ≤ ∑ _e : E, (L : ℝ) * w :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hlen e) hw.le
      _ = (L : ℝ) * s := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hneg]
        ring
  · intro x
    let p : E → ℝ := fun e => if e ∈ support x then (k : ℝ)⁻¹ else 0
    change stagePositiveCost len w p ≤ _
    unfold stagePositiveCost
    have hsum : ∑ e, (len e : ℝ) * (p e ^ 2 / w) =
        ∑ e ∈ support x, (len e : ℝ) * ((k : ℝ)⁻¹ ^ 2 / w) := by
      calc
        _ = ∑ e, if e ∈ support x then (len e : ℝ) * ((k : ℝ)⁻¹ ^ 2 / w) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ support x <;> simp [p, he]
        _ = _ := by
          rw [← Finset.sum_filter]
          simp
    rw [hsum]
    calc
      _ ≤ ∑ _e ∈ support x, (L : ℝ) * ((k : ℝ)⁻¹ ^ 2 / w) :=
        Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen e) (by positivity)
      _ = (L : ℝ) * s := by
        simp only [Finset.sum_const, hcard, nsmul_eq_mul]
        rw [← hpos]
        field_simp

end Qatlib.Concepts.LearningGraphs.FlowComplexity
