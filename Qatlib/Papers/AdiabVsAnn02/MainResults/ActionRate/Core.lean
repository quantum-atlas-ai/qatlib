/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Median
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A central interval for the two supersolutions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

variable {r c : ℝ}

/-- Between the two wells the momentum is strictly positive. -/
theorem core_positive (h : Wells q s θ φ) (hu : u ∈ Set.Ioo (weight θ) (weight φ)) :
    0 < momentum q s u := by
  obtain ⟨hl,hv,_⟩ := locations h
  refine momentum_pos h.1.2 ⟨hl.1.trans hu.1,hu.2.trans hv.2⟩ ?_
  intro he
  exact (belongs h he).elim hu.1.ne' hu.2.ne

/-- Conditions for the upper comparison at the point c between two inner boundaries. -/
def Core (q : ℕ) (s θ φ r a c b δ : ℝ) :=
  weight θ < a ∧ a < c ∧ c < b ∧ b < weight φ ∧ 0 < δ ∧
  (∀ u ∈ Set.Icc a b, δ ≤ momentum q s u) ∧
  r < shape q s (-δ) c-shape q s (-δ) a ∧ r < shape q s (-δ) b-shape q s (-δ) c

/-- One can choose the inner interval, midpoint and tilt so both actions
after tilting still strictly exceed the prescribed threshold. -/
theorem core_exists (h : Wells q s θ φ) (hr : 0 < r)
    (hr' : r < instantonAction q s θ φ/2) :
    ∃ a c b δ, Core q s θ φ r a c b δ := by
  obtain ⟨w,hw,hw'⟩ := exists_between hr'
  obtain ⟨a,c,b,ha,hc,hc',hb,he,he'⟩ := interior_levels h (hr.trans hw) hw'
  obtain ⟨hl,hv,_⟩ := locations h
  have h₁ := hl.1.trans ha
  have h₂ := hb.trans hv.2
  have hm : ContinuousOn (momentum q s) (Set.Icc a b) :=
    (momentum_cont q h.1.2).mono fun _ hu => ⟨h₁.trans_le hu.1,hu.2.trans_lt h₂⟩
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (hc.trans hc').le) hm
  have hp := core_positive h ⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩
  let δ := min (momentum q s u) ((w-r)/2)
  have hd : 0 < δ := lt_min hp (half_pos (sub_pos.mpr hw))
  have hs : δ ≤ (w-r)/2 := min_le_right _ _
  refine ⟨a,c,b,δ,ha,hc,hc',hb,hd,fun _ hv' => (min_le_left _ _).trans (hmin hv'),?_,?_⟩
  · unfold shape
    linarith only [he,hw,hs,mul_le_mul_of_nonneg_left
      (show c-a ≤ 1 by linarith only [hc',h₁,h₂]) hd.le]
  unfold shape
  linarith only [he',hw,hs,mul_le_mul_of_nonneg_left
    (show b-c ≤ 1 by linarith only [hc,h₁,h₂]) hd.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
