/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Peak
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Wells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separated parameter slopes near the two physical contacts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- A positive distance from both singular endpoints. -/
def margin (a b : ℝ) := min a (1-b)/4

/-- Half the difference between the two parameter slopes. -/
def spread (q : ℕ) (a b : ℝ) := (drift q b-drift q a)/2

/-- An explicit coefficient for the displacement of the interpolation parameter. -/
def width (q : ℕ) (a b : ℝ) := peakConstant q (margin a b)/spread q a b

/-- The selected margin is positive and can even be doubled on the
closed interval between the two contacts. -/
theorem margin_bounds (hw : Wells q t θ φ) :
    0 < margin (weight θ) (weight φ) ∧
      2*margin (weight θ) (weight φ) < weight θ ∧
      weight φ < 1-2*margin (weight θ) (weight φ) := by
  have ha := (locations hw).1.1
  have hb := (locations hw).2.1.2
  unfold margin
  exact ⟨div_pos (lt_min ha (sub_pos.mpr hb)) (by norm_num),
    by linarith only [min_le_left (weight θ) (1-weight φ),ha],
    by linarith only [min_le_right (weight θ) (1-weight φ),hb]⟩

/-- The two affine lines in the interpolation parameter cross transversely. -/
theorem spread_pos (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    0 < spread q (weight θ) (weight φ) := by
  have he := hw.2.2.2.1.scaled.value.symm.trans hw.2.2.2.2.scaled.value
  have ht := ActionValues.ordered_arc hq hw
  unfold ActionValues.arc at ht
  apply pos_of_mul_pos_right (a := t) _ hw.1.1.le
  unfold spread drift
  unfold V K at he
  unfold K
  linarith only [he,ht]

/-- Positivity of the coefficient used in all displacement estimates. -/
theorem width_pos (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    0 < width q (weight θ) (weight φ) :=
  div_pos (peakConstant_pos _ (margin_bounds hw).1) (spread_pos hw hq)

/-- Local conditions on the positions of two peaks. -/
def Separated (q : ℕ) (a b u v : ℝ) :=
  u ∈ band (margin a b) ∧ v ∈ band (margin a b) ∧
  spread q a b ≤ drift q b-drift q u ∧ spread q a b ≤ drift q v-drift q a

/-- Both moving positions are eventually in the two slope neighborhoods. -/
theorem separated (hw : Wells q t θ φ) (hq : 3 ≤ q)
    {A B : ℕ → ℝ} (ha : Tendsto A l (𝓝 (weight θ))) (hb : Tendsto B l (𝓝 (weight φ))) :
    ∀ᶠ n in l, Separated q (weight θ) (weight φ) (A n) (B n) := by
  obtain ⟨hc,h₁,h₂⟩ := margin_bounds hw
  have h₃ := (locations hw).2.2
  have h₄ := spread_pos hw hq
  let c := margin (weight θ) (weight φ)
  have hi : weight θ ∈ Set.Ioo c (1-c) :=
    ⟨by unfold c; linarith only [hc,h₁],by unfold c; linarith only [hc,h₂,h₃]⟩
  have hj : weight φ ∈ Set.Ioo c (1-c) :=
    ⟨hi.1.trans h₃,by unfold c; linarith only [hc,h₂]⟩
  have hg : spread q (weight θ) (weight φ) < drift q (weight φ)-drift q (weight θ) := by
    unfold spread at *
    linarith only [h₄]
  have hu := (((drift_continuous q).tendsto _).comp ha).const_sub (drift q (weight φ))
  have hv := (((drift_continuous q).tendsto _).comp hb).sub_const (drift q (weight θ))
  filter_upwards [ha.eventually (isOpen_Ioo.mem_nhds hi),hb.eventually (isOpen_Ioo.mem_nhds hj),
    hu.eventually (Ioi_mem_nhds hg),hv.eventually (Ioi_mem_nhds hg)] with n hu hv hp hq'
  exact ⟨Set.Ioo_subset_Icc_self hu,Set.Ioo_subset_Icc_self hv,le_of_lt hp,le_of_lt hq'⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
