/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimum of the four-sector unitary programming linear program

This file verifies the matching primal and dual certificates of
[JingGuoYaoWang2026], Theorem S6 ([arXiv v1](https://arxiv.org/abs/2609.01419v1)).
The variables are the nonnegative coefficients of the two Choi parts on the
sectors `Φ ⊗ Φ`, `Φ ⊗ Q`, `Q ⊗ Φ`, `Q ⊗ Q`, where `Φ` is the normalized
Bell projection and `Q = I - Φ`. With `m = d² - 1`, multiplying the first two
rows of (S15) by `d²` and the last two by `d` removes their denominators.
The result solves this explicit linear program. The reduction from the channel
optimization to these constraints requires the representation-theoretic
arguments of Lemma S5.
-/

@[expose] public section

namespace Qatlib.Papers.VirtChannel26.FullCPTP

/-- The four coefficients of a Choi part on the Bell and complementary sectors. -/
structure UnitarySectorWeights where
  bellBell : ℝ
  bellComplement : ℝ
  complementBell : ℝ
  complementComplement : ℝ

/-- The scaled equality rows of (S15), together with positivity of both parts
on all four sectors. The system dimension is `d`. -/
def UnitarySectorFeasible (d : ℝ) (x y : UnitarySectorWeights) : Prop :=
  let m := d ^ 2 - 1
  0 ≤ x.bellBell ∧ 0 ≤ x.bellComplement ∧ 0 ≤ x.complementBell ∧
    0 ≤ x.complementComplement ∧
  0 ≤ y.bellBell ∧ 0 ≤ y.bellComplement ∧ 0 ≤ y.complementBell ∧
    0 ≤ y.complementComplement ∧
  (x.bellBell + m * (x.bellComplement + x.complementBell) + m ^ 2 * x.complementComplement) -
    (y.bellBell + m * (y.bellComplement + y.complementBell) + m ^ 2 * y.complementComplement) =
      d ^ 3 ∧
  (x.bellBell + m * x.complementComplement) - (y.bellBell + m * y.complementComplement) =
    d ^ 3 ∧
  x.bellBell + m * x.bellComplement = x.complementBell + m * x.complementComplement ∧
  y.bellBell + m * y.bellComplement = y.complementBell + m * y.complementComplement

/-- The objective of (S15), namely the sum of the positive and negative
trace-scaling coefficients. -/
noncomputable def unitarySectorCost (d : ℝ) (x y : UnitarySectorWeights) : ℝ :=
  (x.complementBell + (d ^ 2 - 1) * x.complementComplement +
    y.complementBell + (d ^ 2 - 1) * y.complementComplement) / d

/-- For dimension at least two, the unitary programming sector program has
minimum `d² - 1`. The source primal point attains it, and the source dual
certificate bounds the objective of every feasible pair. -/
theorem unitarySectorCost_isLeast (d : ℝ) (hd : 2 ≤ d) :
    IsLeast {v : ℝ | ∃ x y, UnitarySectorFeasible d x y ∧ v = unitarySectorCost d x y}
      (d ^ 2 - 1) := by
  have hpos : 0 < d := by linarith
  have hsq : 4 ≤ d ^ 2 := by nlinarith
  have hm : 0 < d ^ 2 - 1 := by linarith
  have hn : 0 ≤ d * (d ^ 2 - 2) := mul_nonneg hpos.le (by linarith)
  constructor
  · refine ⟨⟨d ^ 3 / 2, 0, 0, d ^ 3 / (2 * (d ^ 2 - 1))⟩,
      ⟨0, d * (d ^ 2 - 2) / (2 * (d ^ 2 - 1)), d * (d ^ 2 - 2) / 2, 0⟩, ?_, ?_⟩
    · dsimp only [UnitarySectorFeasible]
      refine ⟨by positivity, le_rfl, le_rfl, by positivity, le_rfl,
        div_nonneg hn (by positivity), div_nonneg hn (by norm_num), le_rfl, ?_, ?_, ?_, ?_⟩
      all_goals
        field_simp [hm.ne']
        ring
    · dsimp only [unitarySectorCost]
      field_simp [hpos.ne', hm.ne']
      ring
  · rintro v ⟨x, y, h, rfl⟩
    obtain ⟨_, hx₁, hx₂, _, hy₀, _, _, hy₃, h₁, h₂, hx, hy⟩ := h
    have hcertificate :
        x.complementBell + (d ^ 2 - 1) * x.complementComplement +
            y.complementBell + (d ^ 2 - 1) * y.complementComplement =
          d * (d ^ 2 - 1) +
            ((d ^ 2 - 1) * x.bellComplement + x.complementBell + y.bellBell +
              (d ^ 2 - 1) * y.complementComplement) := by
      apply (mul_left_cancel₀ (pow_ne_zero 2 hpos.ne'))
      linear_combination -h₁ + d ^ 2 * h₂ - (d ^ 2 - 1) * hx - hy
    rw [unitarySectorCost, le_div_iff₀ hpos, hcertificate, mul_comm (d ^ 2 - 1) d]
    exact le_add_of_nonneg_right (by positivity)

end Qatlib.Papers.VirtChannel26.FullCPTP
