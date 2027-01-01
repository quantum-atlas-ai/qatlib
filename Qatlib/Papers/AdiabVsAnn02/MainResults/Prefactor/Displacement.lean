/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse-size displacement bound from the two moving peaks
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

/-- A pair of local maxima in the two neighborhoods forces the finite
interpolation value to be within an explicit reciprocal error of the switch. -/
theorem displacement (hw : Wells q t θ φ) (hq : 3 ≤ q) (hn : 1000000 ≤ n)
    (h : Mode q n s x) (hi : Peak n x i) (hj : Peak n x j)
    (hp : Separated q (weight θ) (weight φ) (position n i) (position n j)) :
    dist s t ≤ width q (weight θ) (weight φ)/n := by
  obtain ⟨hu,hv,hb,ha⟩ := hp
  have hc := (margin_bounds hw).1
  rw [Real.dist_eq,width,div_right_comm,le_div_iff₀ (spread_pos hw hq)]
  rcases le_total t s with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht)).trans
      (peak_drift hn h hj hc hv hw.2.2.2.1.scaled)
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  apply (mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr (sub_nonpos.mpr ht))).trans
  rw [neg_mul,← mul_neg,neg_sub]
  exact peak_drift hn h hi hc hu hw.2.2.2.2.scaled

/-- All hypotheses about peak neighborhoods are discharged by their
convergence to the two genuine wells. -/
theorem displacement_eventually (hw : Wells q t θ φ) (hq : 3 ≤ q) (hl : l ≤ atTop)
    (hm : ∀ᶠ n in l, Mode q n (S n) (X n))
    (hi : ∀ᶠ n in l, Peak n (X n) (I n)) (hj : ∀ᶠ n in l, Peak n (X n) (J n))
    (ha : Tendsto (fun n => position n (I n)) l (𝓝 (weight θ)))
    (hb : Tendsto (fun n => position n (J n)) l (𝓝 (weight φ))) :
    ∀ᶠ n in l, dist (S n) t ≤ width q (weight θ) (weight φ)/n := by
  filter_upwards [(eventually_ge_atTop 1000000).filter_mono hl,hm,hi,hj,separated hw hq ha hb]
    with n hn h h₁ h₂ h₃
  exact displacement hw hq hn h h₁ h₂ h₃

/-- A finite pair obtained by the balancing construction is locked to
the same inverse-size window. -/
theorem pair_window (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Pair q n (S n) (X n) (I n) (J n)) :
    ∀ᶠ n in U, dist (S n) t ≤ width q (weight θ) (weight φ)/n := by
  obtain ⟨_,ha,hb⟩ := pair_limit hw hq hU hp
  exact displacement_eventually hw hq hU (hp.mono fun _ h => h.1)
    (hp.mono fun _ h => h.2.1) (hp.mono fun _ h => h.2.2.1) ha hb

/-- The flux obstruction used for the converse forces precisely the
same quantitative localization. -/
theorem bottleneck_window (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n) (exp (n*r))) :
    ∀ᶠ n in U, dist (S n) t ≤ width q (weight θ) (weight φ)/n := by
  obtain ⟨ht,ha,hb⟩ := bottleneck_limit hw hq hU hr hp
  obtain ⟨_,hi,hj⟩ := two_peaks hU hr ht hw.1.2.le hp
  exact displacement_eventually hw hq hU (hp.mono fun _ h => h.1) hi hj ha hb

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
