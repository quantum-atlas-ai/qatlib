/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinguishing the fixed split from a minimizing interpolation point
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The critical scale is dominated by one fixed multiple of the actual
minimum over the closed path. -/
theorem minimum_lower : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, core n ≤ K*bushGap n := by
  obtain ⟨K,hK,he⟩ := uniform_lower
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨s,hs,hm⟩ := bush_attains n 1
  have hv := hn s hs
  rw [← gap_eq,hm,minimum_eq] at hv
  exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans hv

/-- For each size the minimum is attained and is no larger than the gap
at the fixed critical time. No equality of the two times is assumed. -/
theorem attained (n : ℕ) :
    (∃ s ∈ Set.Icc (0:ℝ) 1, bushGapAt n s = bushGap n) ∧
      bushGap n ≤ bushGapAt n critical := by
  obtain ⟨s,hs,hm⟩ := bush_attains n 1
  rw [gap_eq,minimum_eq] at hm
  refine ⟨⟨s,hs,hm⟩,?_⟩
  rw [← minimum_eq,← gap_eq]
  exact minimum_le _ _ ⟨critical_single.start,critical_single.time.2.le⟩

/-- Every time producing a gap of at most a fixed multiple of the
critical scale lies within a constant times its square of the split. -/
theorem localization (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Set.Icc (0:ℝ) 1, bushGapAt n s ≤ a*core n →
      |s-critical| ≤ C*core n^2 := by
  obtain ⟨K,hK,he⟩ := uniform_lower
  refine ⟨(K*a)^2,by positivity,?_⟩
  filter_upwards [he] with n hn
  intro s hs hv
  have hh := (hn s hs).trans (mul_le_mul_of_nonneg_left hv hK.le)
  have ht : √|s-critical| ≤ K*a*core n := by
    rw [mul_assoc]
    exact (le_add_of_nonneg_left (core_pos n).le).trans hh
  have hl := pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  rw [sq_sqrt (abs_nonneg _),mul_pow] at hl
  exact hl

/-- All finite minimizers lie in the shrinking critical window. -/
theorem minimizers : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Set.Icc (0:ℝ) 1, bushGapAt n s = bushGap n →
      |s-critical| ≤ C*core n^2 := by
  obtain ⟨a,ha,hu⟩ := minimum_upper
  obtain ⟨C,hC,he⟩ := localization ha
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hu] with n hn hv
  exact fun s hs hh => hn s hs (hh.trans_le hv)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
