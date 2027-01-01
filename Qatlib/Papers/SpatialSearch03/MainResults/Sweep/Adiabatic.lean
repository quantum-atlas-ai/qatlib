/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A marked-location-independent adiabatic search guarantee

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

/-- A single rate and terminal time work for every mark. The initial
rate is at least B, all rates are bounded by M, and the drop over any
interval is at most σ times its length. The spectral tracking error
is at most ε, with failure probability at most ε². -/
structure Adiabatic (n d : ℕ) [NeZero n] (B M ε σ T : ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Positive duration including preparation. -/
  time : 0 < T
  /-- Continuity of the schedule used by the propagator. -/
  continuous : Continuous γ
  /-- Large initial coupling. -/
  start : B ≤ γ 0
  /-- Pure oracle at the end. -/
  finish : γ T = 0
  /-- No large energies hidden in a growing hopping rate. -/
  bounded : ∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc 0 M
  /-- Monotone descent with a prescribed finite speed bound. -/
  slow : ∀ s t, 0 ≤ s → s < t → t ≤ T → 0 < γ s - γ t ∧ γ s - γ t ≤ σ*(t-s)
  /-- Ground-state tracking throughout the actual walk. -/
  tracks : ∀ w : V n d, ∀ t ∈ Set.Icc 0 T, TracksAt w γ t ε
  /-- Success on the final position measurement. -/
  success : ∀ w : V n d, 1 - ε^2 ≤ hit w γ T

/-- A concrete finite-lattice criterion, including the speed bound
on the initial ramp. -/
theorem adiabatic_program {B L ε σ Y q a : ℝ}
    (hn : 1 < n) (hd : 3 ≤ d) (hb : 0 < B) (hl : 0 < L)
    (hy : 0 ≤ Y) (hY : Y^2 = L*width n d) (ha : 0 < a) (hq : 0 < q)
    (h1 : B/a ≤ σ) (h2 : 2*Y/q ≤ σ) (he : errorBound n d L Y q a ≤ ε) :
    Adiabatic n d B (rateCap d B L) ε σ (a+q*Y) (program n d B Y q a) := by
  have hw := width_pos hn (show 0 < d by omega)
  obtain ⟨hr,hm⟩ := initial_rate (B:=B) hd hl hY
  refine ⟨add_pos_of_pos_of_nonneg ha (mul_nonneg hq.le hy),
    program_continuous _ _ _ _ _ _,?_,program_end n d B a hy hq,?_,
    fun _ _ _ hst ht => program_drop n d hb ha hq h1 h2 hst ht,?_,?_⟩
  · rw [program_start _ _ _ _ _ ha]
    exact hr
  · intro t ht
    have hu := program_range n d hb hy ha hq ht
    exact ⟨hu.1,hu.2.trans hm⟩
  · exact fun w _ ht => (program_tracks w hb.le hl hw hy hY.ge ha hq ht).mono he
  · exact fun w => program_hit w B hl hw hy hY.ge ha hq he

/-- Runtime upper bound at fixed dimension, target error, initial
threshold and speed. Both constants precede the lattice size, and the
rate and terminal time precede the unknown marked vertex. -/
def RunsWithin (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ B ε σ : ℝ, 0 < B → 0 < ε → 0 < σ →
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ (T : ℝ) (γ : ℝ → ℝ), T ≤ C*f n ∧ Adiabatic n d B M ε σ T γ

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
