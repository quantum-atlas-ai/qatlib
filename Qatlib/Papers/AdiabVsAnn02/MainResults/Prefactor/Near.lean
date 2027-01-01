/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverse-size localization uniform in every exponentially small gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

private theorem half_open (hw : Wells q t θ φ) (hq : 3 ≤ q) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Ico (0:ℝ) 1,
      1 ≤ 4*(n:ℝ)^4*exp (n*r)*symGapAt q n s ∨
      dist s t ≤ width q (weight θ) (weight φ)/n := by
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply Ultrafilter.eventually_imp.mpr
  intro hs
  rcases U.em (fun n => 4*(n:ℝ)^4*exp (n*r)*symGapAt q n (S n) < 1) with hg|hg
  · have hh : ∀ᶠ n in U, ∃ x i j k, Bottleneck q n (S n) x i j k (exp (n*r)) := by
      filter_upwards [(eventually_ge_atTop 4).filter_mono hU,hs,hg] with n hn h hg'
      exact bottleneck_exists hn hq h (exp_pos _).le hg'
    obtain ⟨X,hx⟩ := ActionRate.select hh
    obtain ⟨I,hi⟩ := ActionRate.select hx
    obtain ⟨J,hj⟩ := ActionRate.select hi
    obtain ⟨P,hp⟩ := ActionRate.select hj
    exact (bottleneck_window hw hq hU hr hp).mono fun _ h => Or.inr h
  exact hg.mono fun _ h => Or.inl (le_of_not_gt h)

/-- The polynomial flux factor can be absorbed before closing the interval.
Any parameter with the stipulated exponential decay is localized on the
same scale, independent of the requested positive rate. -/
theorem near_switch (hw : Wells q t θ φ) (hq : 3 ≤ q) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s < exp (-(n*r)) →
      dist s t ≤ width q (weight θ) (weight φ)/n := by
  filter_upwards [half_open hw hq (half_pos hr),eventually_ge_atTop 4,
    absorb le_rfl tendsto_const_nhds (half_lt_self hr) 4 4] with n he hn ht
  have hi : Set.Ico (0:ℝ) 1 ⊆ {s | exp (-(n*r)) ≤ symGapAt q n s} ∪
      {s | dist s t ≤ width q (weight θ) (weight φ)/n} := by
    intro s hs
    rcases he s hs with h|h
    · left
      have hp := symmetric_positive_at hq (by omega : 3 ≤ n) hs.2.le
      change exp (-(n*r)) ≤ symGapAt q n s
      rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
      exact h.trans (mul_le_mul_of_nonneg_right ht hp.le)
    exact Or.inr h
  have hh := closure_minimal hi ((isClosed_le continuous_const (symmetric_continuous q n)).union
    (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  rw [closure_Ico zero_ne_one] at hh
  exact fun _ hs hg => (hh hs).resolve_left hg.not_ge

/-- Every minimizing time of the physical symmetric matrix is inside the window. -/
theorem minimizers (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s = symGap q n →
      dist s t ≤ width q (weight θ) (weight φ)/n := by
  have ha := hw.action_pos
  have hb := half_pos ha
  filter_upwards [near_switch hw hq (half_pos hb),upper_gap hw hq (half_lt_self ha),
    eventually_ge_atTop 1] with n he hg hn
  intro s hs h
  apply he s hs
  apply (h.trans_le hg).trans_lt
  exact exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left (half_lt_self hb)
    (by positivity : (0:ℝ) < n)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
