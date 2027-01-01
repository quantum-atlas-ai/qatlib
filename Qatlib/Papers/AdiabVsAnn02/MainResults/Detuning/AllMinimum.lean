/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact agreement of the finite minima and their minimizing sets at large sizes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Minimum of the actual full-space ordered gap. -/
def allGap (q n : ℕ) := sInf (allGapAt q n '' Set.Icc (0:ℝ) 1)

/-- The minimum is achieved in every finite full space. -/
theorem all_attains (q n : ℕ) : ∃ s ∈ Set.Icc (0:ℝ) 1, allGapAt q n s = allGap q n :=
  attains (all_continuous q n)

/-- Every value along the path bounds the full minimum from above. -/
theorem all_le (q n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) : allGap q n ≤ allGapAt q n s :=
  csInf_le (isCompact_Icc.image_of_continuousOn (all_continuous q n).continuousOn).bddBelow
    ⟨s,hs,rfl⟩

/-- The polynomial threshold is eventually strictly above any
fixed-rate exponential decay scale. -/
theorem spacing_slow (q : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, exp (-(n*r)) < spacing q n := by
  have ht := absorb le_rfl tendsto_const_nhds (half_pos hr) (4*((q:ℝ)+3)) 3
  filter_upwards [ht,eventually_ge_atTop 1] with n h hn
  rw [mul_zero,exp_zero,mul_one,mul_assoc] at h
  rw [spacing,exp_neg]
  apply (inv_lt_inv₀ (exp_pos _) (by unfold size; positivity)).mpr
  exact h.trans_lt (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (half_lt_self hr) (by positivity)))

/-- Once the sector minimum is below the threshold, the set of
minimizers agrees in both models. -/
theorem equal_sets (hn : 64 ≤ n) (hq : 3 ≤ q) (he : symGap q n < spacing q n) :
    allGap q n = symGap q n ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
      (allGapAt q n s = allGap q n ↔ symGapAt q n s = symGap q n) := by
  obtain ⟨a,ha,ha'⟩ := all_attains q n
  obtain ⟨b,hb,hb'⟩ := symmetric_attains q n
  have hh : allGap q n = symGap q n := by
    apply le_antisymm ((all_le q n hb).trans ((ordered hn hq hb).2.trans_eq hb'))
    exact (le_min he.le (minimum_le q n ha)).trans ((ordered hn hq ha).1.trans_eq ha')
  refine ⟨hh,fun s hs => ?_⟩
  obtain ⟨hl,hu⟩ := ordered hn hq hs
  constructor
  · intro h
    have hp := hl.trans_eq (h.trans hh)
    exact le_antisymm ((min_le_iff.mp hp).resolve_left he.not_ge) (minimum_le q n hs)
  intro h
  exact le_antisymm (hu.trans_eq (h.trans hh.symm)) (all_le q n hs)

/-- The exponential result in the invariant sector forces eventual equality
of the true finite minima, including every choice of a minimizer. -/
theorem eventually_equal (hq : 3 ≤ q) :
    ∀ᶠ n in atTop, allGap q n = symGap q n ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
      (allGapAt q n s = allGap q n ↔ symGapAt q n s = symGap q n) := by
  obtain ⟨s,θ,φ,h,hp⟩ := Triple.action hq
  filter_upwards [eventually_ge_atTop 64,upper_gap h hq (half_lt_self hp),
    spacing_slow q (half_pos hp)] with n hn hu hl
  exact equal_sets hn hq (hu.trans_lt hl)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
