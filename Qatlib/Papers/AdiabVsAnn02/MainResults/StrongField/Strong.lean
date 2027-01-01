/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Levels
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.TerminalWindow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed positive multipliers on the two sides of Eq. (49)

For every fixed multiplier strictly above one, the true ordered gap in
the symmetric sector has a size-independent positive lower bound along
the entire path. The final point gives an upper bound of one on the
minimum. No assertion is made here about a limit value or the critical
multiplier.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

open Filter

/-- A positive constant that works at every interpolation point for
all sufficiently large sizes. -/
def floorGap (d : ℝ) := 4/Frame.scale d

/-- The explicit floor is positive and compatible with the terminal
estimate for each fixed strong field. -/
theorem floor_range (hd : 1 < d) : floorGap d ∈ Set.Ioc (0:ℝ) (1/4) := by
  have hh := Frame.scale_le hd
  have hp : 0 < Frame.scale d := by linarith
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).mpr (by linarith)⟩

/-- The physical level gap has one positive lower bound on the
entire interpolation interval at all sufficiently large sizes. -/
theorem strong_path (hd : 1 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, floorGap d ≤ bushLamGapAt n d s := by
  have hz := near_end hd.le (Frame.threshold d/2)
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (Frame.trialThreshold d))
  filter_upwards [eventually_gt_atTop 0,hb,hz] with n hn ht he
  intro s hs
  rcases eq_or_lt_of_le hs.2 with h|h
  · subst s
    rw [final_gap n (zero_lt_one.trans hd).le]
    exact (floor_range hd).2.trans (by norm_num)
  by_cases h₁ : drive s*n ≤ Frame.threshold d/2
  · exact (floor_range hd).2.trans (he s hs h₁)
  obtain ⟨F⟩ := frame_exists hd ⟨hs.1,h⟩
  apply F.gap hn ht
  unfold drive at h₁
  linarith only [h₁]

/-- The minimum gap is of constant order at every fixed supercritical
multiplier, with the minimum taken over the full closed interval. -/
theorem fixed_strong (hd : 1 < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      γ ≤ bushLamGap n d ∧ bushLamGap n d ≤ 1 := by
  refine ⟨floorGap d,(floor_range hd).1,?_⟩
  filter_upwards [strong_path hd] with n hn
  obtain ⟨s,hs,he⟩ := bush_attains n d
  exact ⟨(hn s hs).trans_eq he,cap n (zero_lt_one.trans hd).le⟩

/-- Both physical alternatives in Section 6 for fixed positive field
multipliers. The size-dependent equal-field example has the separate
theorem BushGap.equal_fields. -/
theorem fixed_fields (hd : 0 < d) :
    (1 < d → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      γ ≤ bushLamGap n d ∧ bushLamGap n d ≤ 1) ∧
    (d < 1 → ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ R ∈ Set.Ioo (0:ℝ) 1,
      ∀ᶠ n : ℕ in atTop, r^n ≤ bushLamGap n d ∧ bushLamGap n d ≤ R^n) :=
  ⟨fixed_strong,fun h => fixed_weak ⟨hd,h⟩⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
