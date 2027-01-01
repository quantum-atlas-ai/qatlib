/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLifted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correct index matching, uniform over all larger comparison spins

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- Reciprocal auxiliary length tends to zero in the ordinary size filter. -/
theorem reciprocal (C : ℝ) : Tendsto (fun n => C/N n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (show ∀ n : ℕ, (n:ℝ) ≤ N n from fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- The ordered levels stay near two separate reference intervals.
The residual cap is phrased at the current size. -/
structure Ready (n : ℕ) : Prop where
  /-- Availability of two distinct sites. -/
  size : 1 ≤ n
  /-- The scaled upper bound has entered the perturbative interval. -/
  small : defectCap/N n ∈ Set.Icc (0:ℝ) 0.1
  /-- Fine separation and absolute positioning for both levels. -/
  all : ∀ a, Band a → ∀ P : Doublet n a, Regular P ∧
    ∀ q, |P.val q-Hermite.energy q sample| ≤ 0.001

/-- The reference control holds for every sufficiently large spin. -/
theorem ready : ∀ᶠ n in atTop, Ready n := by
  have hh (q : Bool) : ∀ᶠ n in atTop, ∀ P : Doublet n sample,
      |P.val q-Hermite.energy q sample| ≤ 0.0005 := by
    have hu : Hermite.energy q sample < Hermite.energy q sample+0.0005 := by linarith
    have hl : Hermite.energy q sample-0.0005 < Hermite.energy q sample := by linarith
    filter_upwards [spin_upper_atTop sample_band hu,spin_lower_atTop sample_band hl]
      with n hn hm P
    exact abs_le.mpr ⟨by linarith only [hm P],by linarith only [hn P]⟩
  filter_upwards [regular_all,eventually_ge_atTop 1,eventually_all.mpr hh,
    (reciprocal defectCap).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1))]
    with n hr hn hs hu
  have hp : 0 < defectCap := cap_pos _
  refine ⟨hn,⟨(div_pos hp (size_pos _)).le,hu.le⟩,fun a ha P => ⟨hr _ ha P,fun q => ?_⟩⟩
  let Q := states n hn sample
  have ht := ((hr _ sample_band Q).close (hr _ ha P) q).trans (band_diameter sample_band ha)
  exact (abs_sub_le (P.val q) (Q.val q) _).trans
    ((add_le_add ht (hs q Q)).trans (by norm_num))

/-- The smaller and larger spectra match by index before the quantitative
residual estimate is invoked. -/
theorem Ready.aligned {D : Doublet m a} (hn : Ready n) (hm : Ready m) (ha : Band a)
    (P : Doublet n a) (q : Bool) :
    |P.val q-D.val q| ≤ 0.002 := by
  refine (abs_sub_le _ (Hermite.energy q sample) _).trans ?_
  rw [abs_sub_comm _ (D.val q)]
  exact (add_le_add ((hn.all _ ha P).2 q) ((hm.all _ ha D).2 q)).trans (by norm_num)

/-- The quantitative error between any two aligned finite levels depends
only on the smaller length. -/
theorem Ready.levels (hn : Ready n) (hm : Ready m) (h : n ≤ m) (ha : Band a)
    (P : Doublet n a) (D : Doublet m a) (q : Bool) :
    |D.val q-P.val q| ≤ 2*(defectCap/N n) := by
  obtain ⟨f,hf,hs⟩ := short_dual n (P.vec q)
  obtain ⟨g,hg⟩ := dual_exists m f
  have he := (hn.all _ ha P).1.accurate h hf hs hg
  exact (hm.all _ ha D).1.error_level (hn.aligned hm ha P q) he hn.small

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
