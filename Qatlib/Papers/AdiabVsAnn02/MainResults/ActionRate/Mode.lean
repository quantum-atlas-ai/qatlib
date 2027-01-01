/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Peaks
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Physical
public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicLowerGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive ground vectors on a natural number lattice
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- State, normalization and eigenpair data for the original finite Hamiltonian.
Only the first n+1 values of x enter any assertion about the state. -/
def Mode (q n : ℕ) (s : ℝ) (x : ℕ → ℝ) :=
  4 ≤ n ∧ 3 ≤ q ∧ s ∈ Set.Ico (0:ℝ) 1 ∧ (∀ i ≤ n, 0 < x i) ∧
    Ground (symH q n s) (clip n x) ∧
    symH q n s *ᵥ clip n x = mean (clip n x) (symH q n s) • clip n x

/-- Realization of the state from the exact positive ground eigenpair. -/
theorem mode_exists (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ x, Mode q n s x := by
  obtain ⟨v,y,hv,hg,he,_⟩ := positive_pair hn hq hs.2
  obtain ⟨x,rfl⟩ := StrongField.extend_clip v
  exact ⟨x,hn,hq,hs,fun i hi => hv ⟨i,by omega⟩,hg,he⟩

/-- A physical mode is evaluated in the open terminal range. -/
theorem Mode.time (h : Mode q n s x) : s ∈ Set.Ico (0:ℝ) 1 := h.2.2.1

/-- Positivity at each physical lattice point. -/
theorem Mode.pos (h : Mode q n s x) (hi : i ≤ n) : 0 < x i := h.2.2.2.1 i hi

/-- Variational ground-state condition for the normalized physical vector. -/
theorem Mode.ground (h : Mode q n s x) : Ground (symH q n s) (clip n x) := h.2.2.2.2.1

/-- Exact finite eigenvector equation, in physical units. -/
theorem Mode.eigen (h : Mode q n s x) :
    symH q n s *ᵥ clip n x = mean (clip n x) (symH q n s) • clip n x := h.2.2.2.2.2

/-- Each physical amplitude is bounded by one. -/
theorem Mode.unit (h : Mode q n s x) (hi : i ≤ n) : x i ≤ 1 :=
  (le_abs_self (x i)).trans (component_bound h.ground.1 ⟨i,by omega⟩)

/-- Two consequences of the finite cubic recurrence, including
arbitrarily small positive fields. -/
theorem Mode.ratios (h : Mode q n s x) (hi : i < n) :
    edge n i*x (i+1) ≤ ratioCost q*n*x i ∧
    x (i+1) ≤ 100*ratioCost q*n*hopping n i s*x i :=
  cubic_ratios h.1 h.2.1 h.time (fun j => h.pos (Nat.le_of_lt_succ j.isLt))
    h.ground h.eigen ⟨i,hi⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
