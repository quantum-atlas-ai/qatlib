/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Continuity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The limiting quartic along arbitrary moving lattice sites
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

variable {ι : Type*} {L : Filter ι} {S A B C D X : ι → ℝ}

/-- Continuity of the layer-to-well conversion factor. -/
theorem factor_cont (hu : Tendsto A L (𝓝 u)) (hi : u ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => factor (A n) rootAtSplit) L (𝓝 (factor u rootAtSplit)) :=
  tendsto_const_nhds.div (hu.sqrt.add (((tendsto_const_nhds.sub hu).sqrt).const_mul _))
    (factor_den hi).ne'

/-- The positive factor in the exact square is continuous on the physical strip. -/
theorem multiple_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u))
    (ht : s ∈ Set.Ioo (0:ℝ) 1) (hi : u ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => multiple (S n) (A n)) L (𝓝 (multiple s u)) := by
  obtain ⟨_,ha,hb,_⟩ := field_cont hs
  obtain ⟨hp,hq,_⟩ := fields ht
  have hr : Tendsto (fun n => reference (S n)) L (𝓝 (reference s)) :=
    (tendsto_const_nhds.add hb).div (ha.const_mul _) (by positivity)
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hs
  have hd := radial_cont hs hu
  have hv : Tendsto (fun n => valley (S n) (A n)) L (𝓝 (valley s u)) :=
    (hc.add (((hs.mul hu).sub hd).div_const 2)).sub (hc.mul (span_cont hu))
  exact (((hc.pow 2).mul (tendsto_const_nhds.add hb)).div (((ha.pow 2).const_mul 2).mul hb)
    (by positivity)).div ((hv.sub (hc.mul (tendsto_const_nhds.sub hr))).add hd)
    (conjugate_pos ⟨ht.1.le,ht.2⟩ hi (reference_bound ht)).ne'

/-- Simultaneous continuity in all four parameters, before taking any limit of the spectrum. -/
theorem model_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u))
    (ha : Tendsto B L (𝓝 α)) (hx : Tendsto X L (𝓝 x))
    (ht : s ∈ Set.Ioo (0:ℝ) 1) (hi : u ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => localModel (S n) (A n) (B n) (X n)) L (𝓝 (localModel s u α x)) :=
  ((multiple_cont hs hu ht hi).mul (((((factor_cont hu hi).pow 2).mul (hx.pow 2)).add
    ((detuning_cont hs hu).mul ha)).pow 2)).sub ((tilt_cont hs hu ht.2).mul hx)

/-- The limiting quartic is continuous on the whole scaled real line. -/
theorem potential_cont (α : ℝ) : Continuous (potential α) := by
  rw [continuous_iff_continuousAt]
  exact fun _ => model_cont tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_id split_in (Set.Ioo_subset_Icc_self center_in)

/-- A finite detuning and a finite scaled displacement select the exact
limiting quartic in the corrected potential. -/
theorem quartic_limit {J I : ι → ℕ} (hc : Tendsto (fun n => core (J n)) L (𝓝 0))
    (ha : Tendsto (fun n => offset (J n) (S n)) L (𝓝 α))
    (hx : Tendsto (fun n => point (J n) (I n)) L (𝓝 x))
    (hi : ∀ᶠ n in L, I n ≤ J n) :
    Tendsto (fun n => (expanded (J n) (S n) (pos (J n) (I n))-baseline (J n) (S n))/
      core (J n)) L (𝓝 (potential α x)) := by
  have hs : Tendsto S L (𝓝 critical) := by
    have hh := ((hc.pow 2).mul ha).const_add critical
    rw [zero_pow (by decide),zero_mul,add_zero] at hh
    exact hh.congr' (Eventually.of_forall fun _ => (offset_eq _ _).symm)
  have hp := (hc.mul hx).const_sub center
  rw [zero_mul,sub_zero] at hp
  have hu : Tendsto (fun n => pos (J n) (I n)) L (𝓝 center) :=
    hp.congr' (Eventually.of_forall fun _ => (pos_eq _ _).symm)
  exact (model_cont hs hu ha hx split_in (Set.Ioo_subset_Icc_self center_in)).congr'
    (((hs.eventually (Ioo_mem_nhds split_in.1 split_in.2)).and hi).mono
      fun _ h => (expansion h.1 h.2).symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
