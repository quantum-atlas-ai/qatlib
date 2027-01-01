/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Discriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A square factorization on both sides of the bush bifurcation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

/-- Center of the critical layer window. -/
def center := home rootAtSplit

/-- Euclidean normalization of the two linear field strengths. -/
def length (s : ℝ) := √(s^2+(1-s)^2)

/-- First coordinate on the unit circle of field strengths. -/
def first (s : ℝ) := s/length s

/-- Second coordinate on the unit circle of field strengths. -/
def second (s : ℝ) := (1-s)/length s

/-- Reference used for analytic continuation of the split potential. -/
def reference (s : ℝ) := (1+second s)/(2*first s)

/-- The reduced expression whose square generates the quartic term. -/
def reduced (s u : ℝ) := u-first s*span u+second s*(1-u)

/-- The multiplier of the reduced square, after rationalization. -/
def multiple (s u : ℝ) :=
  ((1-s)^2*(1+second s)/(2*(first s)^2*second s))/conjugate s u (reference s)

/-- The critical parameter is interior. -/
theorem split_in : critical ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨lt_trans (by norm_num) critical_bracket.1,lt_trans critical_bracket.2 (by norm_num)⟩

/-- The layer center lies strictly between the two endpoints. -/
theorem center_in : center ∈ Set.Ioo (0:ℝ) 1 := home_open root_pos

/-- The field length is positive. -/
theorem length_pos (s : ℝ) : 0 < length s := by
  by_cases hs : s = 0
  · simp [length,hs]
  exact sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (sq_nonneg _))

/-- Squared field length. -/
theorem length_sq (s : ℝ) : length s^2 = s^2+(1-s)^2 := sq_sqrt (by positivity)

/-- The two normalized fields lie in the open first quadrant. -/
theorem fields (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 < first s ∧ 0 < second s ∧ first s^2+second s^2 = 1 := by
  have hl := length_pos s
  refine ⟨div_pos hs.1 hl,div_pos (sub_pos.mpr hs.2) hl,?_⟩
  rw [first,second,div_pow,div_pow,← add_div,← length_sq,div_self (by positivity)]

/-- The continued reference is high enough to keep the conjugate positive. -/
theorem reference_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) : 1/2 ≤ reference s := by
  obtain ⟨ha,hb,hc⟩ := fields hs
  have hu := (sq_le_sq₀ ha.le zero_le_one).mp
    (show first s^2 ≤ (1:ℝ)^2 by linarith only [hc,sq_nonneg (second s)])
  rw [reference,le_div_iff₀ (by positivity)]
  linarith only [hu,hb]

/-- The multiplier is strictly positive even at the two ends of the layer interval. -/
theorem multiple_pos (hs : s ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < multiple s u := by
  obtain ⟨ha,hb,_⟩ := fields hs
  have hc := sub_pos.mpr hs.2
  exact div_pos (by positivity)
    (conjugate_pos ⟨hs.1.le,hs.2⟩ hu (reference_bound hs))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
