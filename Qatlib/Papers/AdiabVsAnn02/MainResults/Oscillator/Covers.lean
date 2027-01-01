/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Grid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compact cell majorants and positivity of the scalar levels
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

/-- The maximal value in each closed pair of adjacent cells furnishes
a covering weight when the shifted potential is everywhere above one. -/
theorem Grid.maximal (D : Grid) (hβ : High α β) :
    ∃ c, D.Covers α β c ∧ ∀ i, ∃ y, |y-D.atIndex i| ≤ D.step ∧ c i = potential α y+β := by
  have h (i : ℕ) : ∃ y, |y-D.atIndex i| ≤ D.step ∧
      ∀ z, |z-D.atIndex i| ≤ D.step → potential α z ≤ potential α y := by
    have hp := D.positive
    have hn : (Set.Icc (D.atIndex i-D.step) (D.atIndex i+D.step)).Nonempty :=
      Set.nonempty_Icc.mpr (by linarith)
    obtain ⟨z,hz,hv⟩ := isCompact_Icc.exists_isMaxOn hn (potential_cont α).continuousOn
    refine ⟨z,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith only [hz.1]
    · linarith only [hz.2]
    intro y hy
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    exact hv (show y ∈ Set.Icc _ _ from ⟨by linarith only [hl],by linarith only [hu]⟩)
  choose y hy using h
  refine ⟨fun i => potential α (y i)+β,?_,fun i => ⟨y i,(hy i).1,rfl⟩⟩
  intro i _
  exact ⟨(by linarith only [hβ.bound (y i),sq_nonneg (y i)]),
    fun z hz => add_le_add_left ((hy i).2 z hz) _⟩

/-- Covering weights bound the mass from above through the diagonal energy. -/
theorem Grid.Covers.mass (h : D.Covers α β c) (f : ℕ → ℝ) :
    mass₁ D.last f ≤ weighted D.last c f :=
  sum_le_sum fun i hi => le_mul_of_one_le_left (sq_nonneg _)
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))).1

/-- The shifted oscillator energy bounds the diagonal energy. -/
theorem Grid.diagonal_le (D : Grid) (c f : ℕ → ℝ) :
    weighted D.last c f ≤ D.cost c f :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg kinetic_pos.le (sq_nonneg _))
    (jumps_nonneg _ _))

/-- The upper scalar quotient is at least one. -/
theorem candidate_ge (h : L ∈ candidates q α β) : 1 ≤ L := by
  obtain ⟨D,c,f,g,μ,hc,_,_,hμ,hu⟩ := h
  obtain ⟨hl,hr⟩ := hu _ _ (first_mode q)
  simp only [capacity,one_smul,zero_smul,add_zero] at hl hr
  exact le_of_mul_le_mul_right (by
    linarith only [hl,hr,hc.mass f,D.diagonal_le c f,jumps_nonneg D.last f] :
      1*μ ≤ L*μ) hμ

/-- The variational level is no larger than any admissible upper test. -/
theorem scalar_le (h : L ∈ candidates q α β) : scalar q α β ≤ L :=
  csInf_le ⟨1,fun _ he => candidate_ge he⟩ h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
