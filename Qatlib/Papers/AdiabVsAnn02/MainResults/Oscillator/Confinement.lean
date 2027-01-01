/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Model
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One common choice of energy origin for all moving positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

variable {ι : Type*} {L : Filter ι} {S A B C D X : ι → ℝ}

/-- Amount to add to obtain a quadratic lower bound on a variable quartic. -/
def reserve (s u α : ℝ) :=
  2+1/(multiple s u*(factor u rootAtSplit^2)^2)-
    2*(detuning s u*α)/factor u rootAtSplit^2 + tilt s u^2/4

private theorem algebra {A p : ℝ} (hA : 0 < A) (hp : 0 < p) (t e x : ℝ) :
    x^2+2 ≤ A*(p*x^2+t)^2-e*x+(2+1/(A*p^2)-2*t/p+e^2/4) := by
  have ht : 2*x^2+2*t/p ≤ A*(p*x^2+t)^2+1/(A*p^2) := by
    field_simp
    linarith only [sq_nonneg (A*p*(p*x^2+t)-1)]
  linarith only [ht,sq_nonneg (x-e/2)]

/-- A single additive reserve controls the entire real line at each physical position. -/
theorem confining (hs : s ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (α x : ℝ) :
    x^2+2 ≤ localModel s u α x+reserve s u α :=
  algebra (multiple_pos hs hu) (sq_pos_of_pos (factor_positive hu)) _ _ _

/-- The reserve remains continuous, including the endpoints of the layer interval. -/
theorem reserve_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u))
    (ha : Tendsto B L (𝓝 α)) (ht : s ∈ Set.Ioo (0:ℝ) 1) (hi : u ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => reserve (S n) (A n) (B n)) L (𝓝 (reserve s u α)) := by
  have hm := multiple_pos ht hi
  have hf := factor_positive hi
  have h₂ := (factor_cont hu hi).pow 2
  have hv := (multiple_cont hs hu ht hi).mul (h₂.pow 2)
  exact ((tendsto_const_nhds.add (tendsto_const_nhds.div hv (by positivity))).sub
    ((((detuning_cont hs hu).mul ha).const_mul 2).div h₂ (by positivity))).add
      (((tilt_cont hs hu ht.2).pow 2).div_const 4)

/-- A strict upper bound for all the limiting reserves. -/
def High (α β : ℝ) : Prop := ∀ u ∈ Set.Icc (0:ℝ) 1, reserve critical u α < β

/-- Existence of a finite additive shift for every real detuning. -/
theorem high_exists (α : ℝ) : ∃ β, High α β := by
  have hh : ContinuousOn (fun u => reserve critical u α) (Set.Icc (0:ℝ) 1) := by
    intro u hu
    have h : ContinuousAt (fun u => reserve critical u α) u :=
      reserve_cont tendsto_const_nhds tendsto_id tendsto_const_nhds split_in hu
    exact h.continuousWithinAt
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hh
  exact ⟨reserve critical u α+1,fun v hv => (hu hv).trans_lt (lt_add_one _)⟩

/-- A particular finite energy shift used for both low levels. -/
def shiftBy (α : ℝ) := Classical.choose (high_exists α)

/-- The chosen shift controls all physical positions in the limiting field. -/
theorem shift_high (α : ℝ) : High α (shiftBy α) := Classical.choose_spec (high_exists α)

/-- Confinement of the limiting oscillator. -/
theorem High.bound (hβ : High α β) (x : ℝ) : x^2+2 ≤ potential α x+β := by
  have hu := Set.Ioo_subset_Icc_self center_in
  exact (confining split_in hu α x).trans (add_le_add_right (hβ center hu).le _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
