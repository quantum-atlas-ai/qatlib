/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Scaling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the oscillator splitting and uniform convergence on compact windows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The critical energy unit tends to zero in the ordinary sense. -/
theorem unit_zero : Tendsto core atTop (𝓝 0) :=
  at_infinity fun _ h => core_zero h

/-- A single tolerance on detuning suffices at every sufficiently large
size for approximation to a specified limiting value. -/
theorem near (α : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ y : ℝ, |y-α| < δ →
      |scaled n y-splitting α| < ε := by
  suffices ∃ m : ℕ, ∀ n ≥ m, ∀ y : ℝ, |y-α| < core m →
      |scaled n y-splitting α| < ε by
    obtain ⟨m,hm⟩ := this
    exact ⟨core m,core_pos _,(eventually_ge_atTop m).mono hm⟩
  by_contra! h
  obtain ⟨U,I,hU,hI,hf⟩ := Critical.diagonal (Q := fun n m =>
    ∃ y : ℝ, |y-α| < core m ∧ ε ≤ |scaled n y-splitting α|) h
  obtain ⟨Y,hy⟩ := select hf
  have ht : Tendsto Y U (𝓝 α) := by
    have hh := (goes_zero (F := fun n => Y n-α) (G := fun n => core (I n))
      (unit_zero.comp hI) (hy.mono fun _ hh => hh.1.le)).add_const α
    simpa only [sub_add_cancel,zero_add] using! hh
  obtain ⟨n,h₁,h₂⟩ := (hy.and ((moving hU ht).eventually (Metric.ball_mem_nhds _ he))).exists
  exact (not_lt.mpr h₁.2) (by simpa only [Metric.mem_ball,Real.dist_eq] using h₂)

/-- The spectral splitting of the limiting tilted quartic is continuous
even though the reference shift was chosen by existence. -/
theorem splitting_cont : Continuous splitting := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hd,hv⟩ := near α (half_pos he)
  refine ⟨δ,hd,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have hh := ((fixed_offset y).sub_const (splitting α)).abs
  exact (le_of_tendsto hh (hv.mono fun _ h => (h y hy).le)).trans_lt (half_lt_self he)

/-- The actual rescaled gaps converge uniformly on every compact interval
of detunings, independent of the choice of maximizing error. -/
theorem compact_convergence (a b : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ Set.Icc a b, |scaled n y-splitting y| < ε := by
  apply ActionRate.all_limits
  intro U hU
  apply all_choices
  intro S
  by_cases hs : ∀ᶠ n in U, S n ∈ Set.Icc a b
  · obtain ⟨x,_,hx⟩ := compact_limit hs
    have ho := ((moving hU hx).sub ((splitting_cont.tendsto x).comp hx)).abs
    rw [sub_self,abs_zero] at ho
    exact (ho.eventually (gt_mem_nhds he)).mono fun _ h _ => h
  exact (Ultrafilter.eventually_not.mpr hs).mono fun _ h p => (h p).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
