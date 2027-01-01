/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingVisits
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Continuum separation from a negative derivative at half weight

For the general profile in Eq. (27), continuity on the physical
interval and the location of all global minima are made explicit.
A negative derivative at one half gives a left band strictly above
the value at one half. We use only strict separations of values.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Filter Set
open scoped Topology
variable {g : ℝ → ℝ} {m : ℝ}

/-- A strict exclusion of right-hand global minimizers. Tied minima
on the left are permitted. -/
def LeftMinima (g : ℝ → ℝ) : Prop :=
  ∀ a ∈ Icc (0:ℝ) 1, IsMinOn g (Icc (0:ℝ) 1) a → a < 1/2

private theorem rising_left (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ d ∈ Ioo (0:ℝ) (1/2), ∀ u ∈ Ico d (1/2), g (1/2) < g u := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).1
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (hs (gt_mem_nhds hm))
  let d : ℝ := 1/2-min (r/2) (1/4)
  have hu : 0 < d := by unfold d; linarith [min_le_right (r/2) (1/4)]
  have hv : d < 1/2 := sub_lt_self _ (lt_min (by linarith) (by norm_num))
  refine ⟨d,⟨hu,hv⟩,fun u hz => ?_⟩
  have ht : u ∈ Metric.ball (1/2:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold d at hz
    constructor <;> linarith [hz.1,hz.2,min_le_left (r/2) (1/4)]
  have hsl : slope g (1/2) u < 0 := h ⟨ht,hz.2⟩
  rw [slope_def_field,div_neg_iff] at hsl
  exact sub_pos.mp (hsl.resolve_right (fun hh => by linarith [hh.2,hz.2])).1

private theorem right_drop {d : ℝ} (hg : HasDerivAt g m (1/2))
    (hd : d < 1/2) (hh : g (1/2) < g d) :
    ∃ b ∈ Ioo d (1/2), ∀ u ∈ Icc b (1/2), g u < (g (1/2)+g d)/2 := by
  have hs : g (1/2) < (g (1/2)+g d)/2 := by linarith
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (gt_mem_nhds hs))
  let b := 1/2-min (r/2) ((1/2-d)/2)
  have hl : d < b := by unfold b; linarith [min_le_right (r/2) ((1/2-d)/2)]
  have hu : b < 1/2 := sub_lt_self _ (lt_min (by linarith) (by linarith))
  refine ⟨b,⟨hl,hu⟩,fun u hz => h ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  unfold b at hz
  constructor <;> linarith [hz.1,hz.2,min_le_left (r/2) ((1/2-d)/2)]

/-- There is a fixed margin between a minimum and the whole right
tail, and another between an interior point d and the layers from
b through one half. All four parameters are independent of n. -/
theorem profile_margin (hc : ContinuousOn g (Icc (0:ℝ) 1)) (hl : LeftMinima g)
    (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ d ∈ Ioo (0:ℝ) (1/2), ∃ b ∈ Ioo d (1/2),
      ∃ ε : ℝ, 0 < ε ∧ (∀ u ∈ Icc d 1, g a+3*ε ≤ g u) ∧
        ∀ u ∈ Icc b (1/2), g u+3*ε ≤ g d := by
  obtain ⟨d,hd,hd'⟩ := rising_left hg hm
  obtain ⟨b,hb,hb'⟩ := right_drop hg hd.2 (hd' d ⟨le_rfl,hd.2⟩)
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  have he (u : ℝ) (hu : u ∈ Icc d 1) : g a < g u := by
    rcases lt_or_ge u (1/2) with h|h
    · exact (hmin (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1)).trans_lt
        (hd' u ⟨hu.1,h⟩)
    by_contra! h'
    have h₀ : u ∈ Icc (0:ℝ) 1 := ⟨hd.1.le.trans hu.1,hu.2⟩
    have hx : IsMinOn g (Icc (0:ℝ) 1) u := fun _ hv => h'.trans (hmin hv)
    exact h.not_gt (hl u h₀ hx)
  have hw : d ≤ 1 := by linarith [hd.2]
  obtain ⟨y,hy,hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hw)
    (hc.mono (Icc_subset_Icc_left hd.1.le))
  let ε := min ((g y-g a)/4) ((g d-g (1/2))/8)
  have h₁ : ε ≤ (g y-g a)/4 := min_le_left _ _
  have h₂ : ε ≤ (g d-g (1/2))/8 := min_le_right _ _
  have h₃ := he y hy
  have h₄ := hd' d ⟨le_rfl,hd.2⟩
  have hp : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨a,ha,d,hd,b,hb,ε,hp,fun u hu => ?_,fun u hu => ?_⟩
  · exact le_trans (by linarith) (hy' hu)
  · linarith [hb' u hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
