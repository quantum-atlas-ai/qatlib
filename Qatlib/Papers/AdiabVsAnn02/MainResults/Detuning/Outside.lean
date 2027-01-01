/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.SiteLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The right-hand row estimate near and away from the second well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

private theorem mix_above (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : r < a) (hb : r < b) : r < mix t a b := by
  have hh := mix_lt ht (neg_lt_neg ha) (neg_lt_neg hb)
  unfold mix at *
  linarith only [hh]

/-- Strict excess above the limiting minimum on the right side whenever
the limiting position differs from the right well. -/
theorem away_right (hw : Wells 3 s θ φ) (hδ : 0 < δ)
    (hd : ∀ v, |v-weight φ| < 2*δ → 0 < principal s (weight φ) v)
    (hu : u ∈ Set.Ioc (weight θ) 1) (hv : u ≠ weight φ) :
    bottom 3 s < mix (cutoff (weight φ) δ u) (corrected s (weight φ) u 0) (V 3 s u) := by
  have hh := locations hw
  have hx : u ∈ Set.Icc (0:ℝ) 1 := ⟨(hh.1.1.trans hu.1).le,hu.2⟩
  have h₀ : bottom 3 s < V 3 s u := by
    refine (bottom_le 3 s hx).lt_of_ne ?_
    intro he
    have hb : Best 3 s u := ⟨hx,fun v h => he.symm.le.trans (bottom_le _ _ h)⟩
    exact (belongs hw hb).elim hu.1.ne' hv
  rcases lt_or_ge |u-weight φ| (2*δ) with ht|ht
  · refine mix_above (cutoff_range _ _ _) ?_ h₀
    have he := corrected_expansion hh.2.1 hw.2.2.2.2.scaled hx.1 zero_le_one
    rw [← hw.2.2.2.2.scaled.value,show fraction 0 = 1 by norm_num [fraction],
      one_mul,one_mul,zero_mul,add_zero] at he
    exact sub_pos.mp (he.symm ▸ mul_pos (hd u ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv)))
  rw [cutoff_off hδ ht]
  simpa [mix] using h₀

private theorem stays_on (hδ : 0 < δ) (hu : Tendsto S l (𝓝 p)) :
    ∀ᶠ n in l, cutoff p δ (S n) = 1 := by
  filter_upwards [Metric.tendsto_nhds.mp hu δ hδ] with n hh
  rw [Real.dist_eq] at hh
  exact cutoff_on hδ hh.le

/-- Both adjacent interpolation weights become identically one near the right well. -/
theorem near_right (hw : Wells 3 s θ φ) (hδ : 0 < δ) (hl : l ≤ atTop)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 (weight φ))) :
    ∀ᶠ n : ℕ in l, factor n*bottom 3 s-1/40/n < rowFloor n (I n) s (weight φ) δ := by
  have hu := hx.sub (mesh hl 1)
  rw [sub_zero] at hu
  filter_upwards [local_lower hw hl hx,stays_on hδ hx,stays_on hδ hu,
    (eventually_ge_atTop 1).filter_mono hl] with n he h₁ h₂ hn
  rw [rowFloor,outgoing,incoming,h₁,h₂,cubic_eq hn]
  rw [corrected,fraction_eq] at he
  simpa only [mix,one_mul,sub_self,zero_mul,add_zero] using he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
