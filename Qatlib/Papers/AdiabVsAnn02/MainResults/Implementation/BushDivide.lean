/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushExpand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compact lower bounds and first corrections for the field coefficients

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

/-- A coefficient positive on the entire limiting physical interval has a
uniform positive lower bound along every near-critical schedule. -/
theorem Expands.floor (h : Expands W)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < W critical u) (hs : NearTime S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, i ≤ n → C ≤ W (S n) (pos n i) := by
  have hc : ContinuousOn (W critical) (Set.Icc (0:ℝ) 1) := by
    intro u hu
    have ht : ContinuousAt (W critical) u :=
      (h.continuous u hu).comp (f := fun x => (critical,x))
        (continuousAt_const.prodMk continuousAt_id)
    exact ht.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hc
  refine ⟨W critical u/2,half_pos (hp u hu),?_⟩
  apply ActionRate.all_limits
  intro U hU
  apply ActionRate.all_choices
  intro I
  by_cases hi : ∀ᶠ n in U, I n ≤ n
  · obtain ⟨x,hx,ht⟩ := ActionRate.compact_limit
      (hi.mono fun _ h => Set.Ioo_subset_Icc_self (pos_range h))
    have hz : W critical u/2 < W critical x := (half_lt_self (hp _ hu)).trans_le (hm hx)
    have hh := (h.continuous _ hx).tendsto.comp ((hs.limit.mono_left hU).prodMk_nhds ht)
    exact (hh.eventually (lt_mem_nhds hz)).mono fun _ h _ => h.le
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ h p => (h p).elim

/-- Inversion of a uniformly positive field. -/
theorem Expands.inv (h : Expands W) (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < W critical u) :
    Expands (fun s u => (W s u)⁻¹) := by
  obtain ⟨x,hx⟩ := h.first
  refine ⟨fun _ hu => (h.continuous _ hu).inv₀ (hp _ hu).ne',
    -x/(W critical Oscillator.center)^2,fun S hs => ?_⟩
  obtain ⟨C,hC,hv⟩ := h.floor hp hs
  exact (hx _ hs).inv (hp _ center_closed) hC hv

/-- Quotient with denominator positive on the limiting interval. -/
theorem Expands.div (h : Expands W) (g : Expands V) (hp : ∀ u ∈ Set.Icc (0:ℝ) 1,
    0 < V critical u) : Expands (fun s u => W s u/V s u) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hp)

/-- Square roots of physical expressions need not be differentiable at
the endpoints, only at the interior expansion point. -/
theorem Expands.root (h : Expands W) (hp : 0 < W critical Oscillator.center)
    (hv : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ W s u) :
    Expands (fun s u => √(W s u)) := by
  obtain ⟨x,hx⟩ := h.first
  refine ⟨fun _ hu => (h.continuous _ hu).sqrt,
    x/(2*√(W critical Oscillator.center)),fun S hs => (hx _ hs).sqrt hp ?_⟩
  filter_upwards [hs.inside] with n hn i hi
  exact hv _ hn _ (Set.Ioo_subset_Icc_self (pos_range hi))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
