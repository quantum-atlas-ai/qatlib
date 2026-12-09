/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.DepthCompose
public import Qatlib.Papers.StreamlineTDA22.MainResults.RankAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charged depth at the measured rank precision

The finite phase-estimation register of [StreamlineTDA22], Theorem 3 and
Appendix D has a ceiling in its size. Substituting its exact mark count
into the serial depth accounts for the ceiling, the preparation density,
and the separate normalization and gap of the projector filter.
-/

set_option autoImplicit false

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- The number of phase-estimation outcomes at the conservative rank
precision of [StreamlineTDA22], Appendix D. -/
noncomputable def rankPhaseSteps (α s B Δ : ℝ) : ℕ :=
  max 2 ⌈6 * Real.pi * α / (Δ / (8 * Real.sqrt (s * B)))⌉₊

/-- The exact mark count of the measured rank word satisfies the
inverse-precision bound with a uniform rounding allowance. -/
theorem rank_phase_marks {α s β B Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hΔβ : Δ ≤ β)
    (hβs : β ≤ s) (hβB : β ≤ B) :
    ((rankPhaseSteps α s B Δ - 1 : ℕ) : ℝ) ≤
      (8 * (6 * Real.pi * α + 1)) * Real.sqrt (s * B) / Δ := by
  have hβ : 0 < β := hΔ.trans_le hΔβ
  have hs : 0 < s := hβ.trans_le hβs
  have hB : 0 < B := hβ.trans_le hβB
  let r := Real.sqrt (s * B)
  let δ := Δ / (8 * r)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hs hB)
  have hδ : 0 < δ := div_pos hΔ (by positivity)
  have hrβ : β ≤ r := by
    apply (sq_le_sq₀ hβ.le hr.le).mp
    change β ^ 2 ≤ Real.sqrt (s * B) ^ 2
    rw [Real.sq_sqrt (mul_nonneg hs.le hB.le), pow_two]
    exact mul_le_mul hβs hβB hβ.le hs.le
  have hone : 1 ≤ 8 * r / Δ := by
    apply (le_div_iff₀ hΔ).mpr
    linarith [hΔβ.trans hrβ, hr.le]
  obtain ⟨hM, _, hstep⟩ := rank_ae_steps hα hδ
  have hM₁ : 1 ≤ rankPhaseSteps α s B Δ := one_le_two.trans hM
  have hcast : ((rankPhaseSteps α s B Δ - 1 : ℕ) : ℝ) =
      (rankPhaseSteps α s B Δ : ℝ) - 1 := by
    rw [Nat.cast_sub hM₁, Nat.cast_one]
  rw [hcast]
  calc
    _ ≤ max 2 (6 * Real.pi * α / δ + 1) - 1 := sub_le_sub_right hstep _
    _ ≤ 6 * Real.pi * α / δ + 1 := by
      have hnonneg : 0 ≤ 6 * Real.pi * α / δ := by positivity
      exact (sub_le_iff_le_add).mpr (max_le (by linarith) (by linarith))
    _ ≤ (6 * Real.pi * α) * (8 * r / Δ) + 8 * r / Δ := by
      have he : 6 * Real.pi * α / δ = (6 * Real.pi * α) * (8 * r / Δ) := by
        dsimp only [δ]
        rw [div_div_eq_mul_div, mul_div_assoc]
      rw [he]
      exact add_le_add le_rfl hone
    _ = _ := by dsimp only [r]; ring

/-- In Appendix D, a state-preparation factor `√(D/s)` and filter
factor `W/(g√h)` yield the dense depth bound once the exact
phase-estimation count for the second experiment is used. The cost of
the first experiment and the local primitive costs can be accounted for
independently. -/
theorem measured_dense_depth (schedule : SerialDepth) {D s β B Δ α W g h : ℝ}
    (hα : 0 < α) (hΔ : 0 < Δ) (hΔβ : Δ ≤ β)
    (hβs : β ≤ s) (hsD : s ≤ D) (hβB : β ≤ B)
    (hW : 0 ≤ W) (hg : 0 < g) (hh : 0 < h)
    (hfactor : 1 ≤ W / (g * Real.sqrt h))
    (hcount : schedule.iterations = rankPhaseSteps α s B Δ - 1)
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt (D / s))
    (hf : (schedule.filtering : ℝ) ≤ W / (g * Real.sqrt h)) :
    (schedule.total : ℝ) ≤
      (8 * (6 * Real.pi * α + 1)) * Real.sqrt (D * B) / Δ *
        (W / (g * Real.sqrt h)) *
        ((schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ)) := by
  have hβ := hΔ.trans_le hΔβ
  have hs := hβ.trans_le hβs
  have hB := hβ.trans_le hβB
  let a := 8 * (6 * Real.pi * α + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / (Δ / a) := by
    rw [hcount, div_div_eq_mul_div, mul_comm (Real.sqrt (s * B)) a]
    exact rank_phase_marks hα hΔ hΔβ hβs hβB
  have hd := dense_depth_bound schedule hs hsD hB.le (div_pos hΔ ha) hW hg hh hfactor hi hp hf
  rw [div_div_eq_mul_div, mul_comm (Real.sqrt (D * B)) a] at hd
  exact hd

end Qatlib.Papers.StreamlineTDA22.MainResults
