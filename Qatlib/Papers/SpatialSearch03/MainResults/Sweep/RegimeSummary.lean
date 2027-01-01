/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Quadratic
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Adiabatic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exclusion of full square-root-volume search in the low-dimensional regimes

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- Every positive dimension through four excludes the full quadratic
speedup, even for continuous descents which can leave the ground state. -/
theorem no_full_speedup (hd : 0 < d) (hu : d ≤ 4) : NoQuadratic d := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with h|h|h|h
  · subst d;exact no_quadratic_one
  · subst d;exact no_quadratic_two
  · subst d;exact no_quadratic_three
  · subst d;exact no_quadratic_four

/-- The lower bound explicitly contradicts the existence of a family
as in the constructive upper bound, at square-root time. -/
theorem NoQuadratic.excludes (h : NoQuadratic d) :
    ¬ RunsWithin d (fun n => Real.sqrt ((n:ℝ)^d)) := by
  intro ha
  obtain ⟨M,C,_,hc,he⟩ := ha 1 (1/2) 1 zero_lt_one (by norm_num) zero_lt_one
  have hl := h (1/2) C (by norm_num) hc
  obtain ⟨n,hn,h1,h2⟩ := ((eventually_gt_atTop 0).and (he.and hl)).exists
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨T,γ,ht,hg⟩ := h1
  have hm : AntitoneOn γ (Set.Icc 0 T) := by
    intro s hs t hst hu
    rcases hu.eq_or_lt with hu|hu
    · rw [hu]
    · exact (sub_pos.mp (hg.slow s t hs.1 hu hst.2).1).le
  have hp : 1/2 ≤ hit (0 : V n d) γ T := by linarith [hg.success 0]
  exact not_lt.mpr ht (h2 0 γ T hg.continuous hg.time.le hm hg.finish.ge hp)

/-- The precise version of the weaker reading of the no-speedup
sentence. It is consistent with a sublinear cubic-lattice schedule. -/
theorem no_quadratic_family (hd : 0 < d) (hu : d ≤ 4) :
    ¬ RunsWithin d (fun n => Real.sqrt ((n:ℝ)^d)) :=
  (no_full_speedup hd hu).excludes

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
