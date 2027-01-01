/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BiasThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What a lower bound on the initial error can guarantee

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open GeneralAncilla
variable {s L : ℝ}

namespace Bias

/-- Solve the equality between a prior lower bound and the threshold. -/
def atBound (L : ℝ) := (1+L)/(2*(1-L))

/-- On the positive domain, the equality prescription is feasible exactly
up to the upper limit one third. -/
theorem feasible (hl : 0 < L) (hu : L < 1) :
    1/2 < atBound L ∧ (atBound L ≤ 1 ↔ L ≤ 1/3) := by
  have h : 0 < 2*(1-L) := by linarith
  rw [atBound,lt_div_iff₀ h,div_le_iff₀ h]
  exact ⟨by linarith,by constructor <;> intro hh <;> linarith⟩

/-- A feasible equality prescription is the unique one solving the equation. -/
theorem equality_rule (hr : 1/2 < r) (hu : L < 1) :
    threshold r = L ↔ r = atBound L := by
  rw [threshold,atBound,div_eq_iff (by linarith),eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Existence with a genuine physical coin characterizes the range even if
one tries a different implementation of the prescription. -/
theorem existence (hl : 0 < L) :
    (∃ r, 1/2 < r ∧ r ≤ 1 ∧ threshold r = L) ↔ L ≤ 1/3 := by
  constructor
  · rintro ⟨r,hr,hu,rfl⟩
    exact (threshold_mem _ hr hu).2
  · intro hh
    have hu : L < 1 := by linarith
    obtain ⟨hp,ht⟩ := feasible hl hu
    exact ⟨atBound L,hp,ht.mpr hh,(equality_rule hp hu).mpr rfl⟩

/-- Matching the bound can never give strict improvement at the left endpoint. -/
theorem boundary_tie (hl : 0 < L) (hu : L ≤ 1/3) (q : ℕ) :
    generalError L (atBound L) q = L^(2*q+1) := by
  have ht : L < 1 := by linarith
  have hr := (feasible hl ht).1
  by_cases h : q = 0
  · subst q
    simp [generalError]
  · exact (equal hr hl ht (Nat.pos_of_ne_zero h)).mpr ((equality_rule hr ht).mpr rfl).symm

/-- On a closed prior interval the matched prescription guarantees a weak
inequality and strict gain exactly in the interior for positive budgets. -/
theorem guaranteed (hl : 0 < L) (hu : L ≤ 1/3) (he : ε ∈ Set.Icc L 1) (hq : 0 < q) :
    generalError ε (atBound L) q ≤ ε^(2*q+1) ∧
      (generalError ε (atBound L) q < ε^(2*q+1) ↔ ε ∈ Set.Ioo L 1) := by
  have ht : L < 1 := by linarith
  have hr := (feasible hl ht).1
  have hh := (equality_rule hr ht).mpr rfl
  rcases he.2.eq_or_lt with rfl | h
  · simp [(extreme _ _).2]
  have hp := hl.trans_le he.1
  rw [← not_lt,worsens hr hp h hq,improves hr hp h hq,hh]
  exact ⟨not_lt.mpr he.1,⟨fun u => ⟨u,h⟩,fun u => u.1⟩⟩

/-- Every positive lower bound admits a single valid bias with strict improvement
throughout the interval up to but excluding initial failure one. -/
theorem strict_choice (hl : 0 < L) :
    ∃ r, r ∈ Set.Ioc (1/2:ℝ) 1 ∧ ∀ ε ∈ Set.Ico L 1, ∀ q : ℕ, 0 < q →
      generalError ε r q < ε^(2*q+1) := by
  have hh : 0 < min (L/2) (1/3) := by positivity
  obtain ⟨r,hr,hu,he⟩ := (existence hh).mpr (min_le_right _ _)
  refine ⟨r,⟨hr,hu⟩,fun ε ht q hq => ?_⟩
  rw [improves hr (hl.trans_le ht.1) ht.2 hq,he]
  exact (min_le_left _ _).trans_lt ((by linarith : L/2 < L).trans_le ht.1)

/-- Without a positive prior, every fixed upward bias is strictly worse
on some interior error, for every positive budget. -/
theorem no_prior (hr : 1/2 < r) (hu : r ≤ 1) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ q : ℕ, 0 < q → ε^(2*q+1) < generalError ε r q := by
  have hh : 0 < threshold r ∧ threshold r ≤ 1/3 := threshold_mem r hr hu
  have hp : 0 < threshold r/2 := by linarith
  have hl : threshold r/2 < 1 := by linarith
  exact ⟨_,⟨hp,hl⟩,fun _ hq => (worsens hr hp hl hq).mpr (by linarith)⟩

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
