/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sampling a scalar trial onto a finite translated spin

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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- Placing the grid in spin coordinates subtracts the translation only from its origin. -/
def back (D : Grid) : Grid := ⟨D.last,D.start-pivot,D.step,D.positive⟩

/-- Translation cancels exactly in every mesh distance. -/
theorem back_eq (D : Grid) (i : ℕ) (x : ℝ) :
    x+pivot-D.atIndex i = x-(back D).atIndex i := by
  simp only [back,Grid.atIndex]
  ring

/-- A fixed coarse potential cover controls every translated subdivision
with an arbitrarily small relative loss. -/
theorem placed (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (he : 0 < ε)
    (hc : D.Covers (time a) (shiftBy (time a)) w) :
    ∀ᶠ n in U, ∀ l p, Placement (back D) width n l p → ∀ f, Dirichlet D.last f →
      weighted n (shiftedSite n a) (Oscillator.sample D.last l p f) ≤
        p*((1+ε)*weighted D.last w f) := by
  have hu := spacing_zero hU width
  have hv := hu.const_mul ((D.last:ℝ)+1)
  rw [mul_zero] at hv
  filter_upwards [shifted_uniform hU a (back D).radius he hv,
    hu.eventually (gt_mem_nhds zero_lt_one),(eventually_ge_atTop 1).filter_mono hU]
    with n hh ht hn l p d f hf
  have he' : (1+ε)*weighted D.last w f = weighted D.last (fun i => (1+ε)*w i) f := by
    simp only [weighted,mul_assoc,mul_sum]
  rw [he']
  apply hf.sample_weighted d.count d.valid
  intro i hi j hj
  obtain ⟨hm,hr,y,hy,hz,hw⟩ := d.sites width_pos ht.le hi hj
  have hq := (abs_le.mp (hh _ hm hr y hw)).2
  have h (k : ℕ) (hk : k ≤ D.last) (hd : |y-(back D).atIndex k| ≤ D.step) :
      shiftedSite n a (l+(p*i+j)) ≤ (1+ε)*w k := by
    obtain ⟨hl,hv'⟩ := hc k hk
    rw [← back_eq] at hd
    linarith only [hq,hv' (y+pivot) hd,le_mul_of_one_le_right he.le hl]
  exact ⟨by linarith only [translated_ge ha hn hm,sq_nonneg (location n width (l+(p*i+j)))],
    h i hi.le hy,h (i+1) hi hz⟩

/-- The shifted sampling preserves the kinetic comparison because the step is unchanged. -/
theorem placed_cost (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (he : 0 < ε)
    (hc : D.Covers (time a) (shiftBy (time a)) w) :
    ∀ᶠ n in U, ∃ l p, Placement (back D) width n l p ∧ ∀ f, Dirichlet D.last f →
      positiveBench n a (Oscillator.sample D.last l p f) ≤ p*((1+ε)*D.cost w f) := by
  filter_upwards [placements hU width_pos (back D),placed hU ha he hc,
    sampled_kinetic hU width_pos he (back D)] with n hh hp hk
  obtain ⟨l,p,d⟩ := hh
  refine ⟨l,p,d,fun f hf => ?_⟩
  rw [Grid.cost,mul_add,mul_add]
  exact add_le_add (hp _ _ d f hf) (hk _ _ d f hf)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
