/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common first correction for every near-critical schedule

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- Interpolation parameters in the critical time window, with no
prescribed expansion of their quadratic detuning. -/
def NearTime (S : ℕ → ℝ) := Rate 2 (fun n => S n-critical)

/-- The physical time itself converges to the bifurcation point. -/
theorem NearTime.limit (h : NearTime S) : Tendsto S atTop (𝓝 critical) := by
  unfold NearTime at h
  have ht := (h.zero (by decide)).add_const critical
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- All such schedules are eventually strictly interior. -/
theorem NearTime.inside (h : NearTime S) :
    ∀ᶠ n in atTop, S n ∈ Set.Ioo (0:ℝ) 1 :=
  h.limit.eventually (Ioo_mem_nhds split_in.1 split_in.2)

/-- A coefficient has one expansion, with the same signed derivative
for all bounded detunings. Continuity at all physical coordinates also
permits inversion of positive expressions uniformly up to the ends. -/
structure Expands (W : ℝ → ℝ → ℝ) : Prop where
  /-- Continuity in the two physical variables. -/
  continuous : ∀ u ∈ Set.Icc (0:ℝ) 1,
    ContinuousAt (fun z : ℝ × ℝ => W z.1 z.2) (critical,u)
  /-- Existence of the common first-order coefficient with a quadratic remainder. -/
  first : ∃ b, ∀ S, NearTime S →
    Jet (fun n i => W (S n) (pos n i)) (W critical Oscillator.center) b

/-- The base point belongs to the full physical interval. -/
theorem center_closed : Oscillator.center ∈ Set.Icc (0:ℝ) 1 :=
  Set.Ioo_subset_Icc_self center_in

/-- Constants have a common expansion. -/
theorem expands_const (a : ℝ) : Expands (fun _ _ => a) :=
  ⟨fun _ _ => continuousAt_const,0,fun _ _ => jet_const _⟩

/-- The time variable contributes no linear displacement. -/
theorem expands_time : Expands (fun s _ => s) :=
  ⟨fun _ _ => continuousAt_fst,0,fun _ h => jet_time h⟩

/-- Layer coordinate on the original finite chain. -/
theorem expands_layer : Expands (fun _ u => u) :=
  ⟨fun _ _ => continuousAt_snd,-1,fun _ _ => jet_pos⟩

/-- Addition preserves a common linear term. -/
theorem Expands.add (h : Expands W) (g : Expands V) :
    Expands (fun s u => W s u+V s u) := by
  obtain ⟨x,hx⟩ := h.first
  obtain ⟨y,hy⟩ := g.first
  exact ⟨fun _ ht => (h.continuous _ ht).add (g.continuous _ ht),
    x+y,fun _ hs => (hx _ hs).add (hy _ hs)⟩

/-- Subtraction of physical coefficients. -/
theorem Expands.sub (h : Expands W) (g : Expands V) :
    Expands (fun s u => W s u-V s u) := by
  obtain ⟨x,hx⟩ := h.first
  obtain ⟨y,hy⟩ := g.first
  exact ⟨fun _ ht => (h.continuous _ ht).sub (g.continuous _ ht),
    x-y,fun _ hs => (hx _ hs).sub (hy _ hs)⟩

/-- Products do not require control of the individual optimizer displacement. -/
theorem Expands.mul (h : Expands W) (g : Expands V) :
    Expands (fun s u => W s u*V s u) := by
  obtain ⟨x,hx⟩ := h.first
  obtain ⟨y,hy⟩ := g.first
  exact ⟨fun _ ht => (h.continuous _ ht).mul (g.continuous _ ht),
    x*V critical Oscillator.center+W critical Oscillator.center*y,
      fun _ hs => (hx _ hs).mul (hy _ hs)⟩

/-- Any fixed integral power has a first-order expansion. -/
theorem Expands.pow (h : Expands W) (k : ℕ) : Expands (fun s u => W s u^k) := by
  induction k with
  | zero => simpa only [pow_zero] using expands_const 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
