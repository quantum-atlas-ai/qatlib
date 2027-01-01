/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Near
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.AllRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same quantitative window for the full Hilbert space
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

open Detuning

/-- Any full-space gap below a prescribed exponential is necessarily
a symmetric gap for all sufficiently large sizes. Its time lies within
the same explicit reciprocal distance of the switch. -/
theorem full_near (hw : Wells q t θ φ) (hq : 3 ≤ q) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, allGapAt q n s < exp (-(n*r)) →
      allGapAt q n s = symGapAt q n s ∧ dist s t ≤ width q (weight θ) (weight φ)/n := by
  filter_upwards [eventually_ge_atTop 64,spacing_slow q hr,near_switch hw hq hr]
    with n hn hh he
  intro s hs hg
  obtain ⟨hl,hu⟩ := ordered hn hq hs
  have hl' := (min_le_iff.mp hl).resolve_left (hg.trans hh).not_ge
  exact ⟨le_antisymm hu hl',he s hs (hl'.trans_lt hg)⟩

/-- Every minimizer of the full-space gap has an O(1/n) displacement
from the limiting scalar coexistence time. -/
theorem full_minimizers (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, allGapAt q n s = allGap q n →
      dist s t ≤ width q (weight θ) (weight φ)/n := by
  filter_upwards [eventually_equal hq,minimizers hw hq] with n he ht
  exact fun s hs h => ht s hs ((he.2 s hs).mp h)

/-- The displacement for q=3 is strictly positive despite the inverse-size
upper bound, for either definition of the minimizing time. -/
theorem three_window (hw : Wells 3 t θ φ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      symGapAt 3 n s = symGap 3 n ∨ allGapAt 3 n s = allGap 3 n →
      dist s t ∈ Set.Ioc (0:ℝ) (width 3 (weight θ) (weight φ)/n) := by
  filter_upwards [eventually_equal (show 3 ≤ (3:ℕ) by decide),minimizers hw le_rfl,strict_shift hw]
    with n he ht hg
  intro s hs h
  have hh := h.elim id (he.2 s hs).mp
  refine ⟨dist_pos.mpr ?_,ht s hs hh⟩
  rintro rfl
  exact hg.ne hh.symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
