/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Displacement
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical modes in the reciprocal parameter window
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

/-- A large finite system with its exact positive eigenmode, a time in
the proved window and one interior peak. -/
def Frame (q n : ℕ) (s t a b : ℝ) (x : ℕ → ℝ) :=
  1000000 ≤ n ∧ Mode q n s x ∧ dist s t ≤ width q a b/n ∧
    ∃ i, Peak n x i ∧ position n i ∈ band (margin a b)

/-- The two peak regions give all finite hypotheses directly. -/
theorem frame (hw : Wells q t θ φ) (hq : 3 ≤ q) (hn : 1000000 ≤ n)
    (h : Mode q n s x) (hi : Peak n x i) (hj : Peak n x j)
    (hp : Separated q (weight θ) (weight φ) (position n i) (position n j)) :
    Frame q n s t (weight θ) (weight φ) x :=
  ⟨hn,h,displacement hw hq hn h hi hj hp,_,hi,hp.1⟩

/-- Simultaneous control of the balancing modes. -/
theorem pair_frame (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Pair q n (S n) (X n) (I n) (J n)) :
    ∀ᶠ n in U, Frame q n (S n) t (weight θ) (weight φ) (X n) := by
  obtain ⟨_,ha,hb⟩ := pair_limit hw hq hU hp
  filter_upwards [(eventually_ge_atTop 1000000).filter_mono hU,hp,separated hw hq ha hb]
    with n hn h he
  exact frame hw hq hn h.1 h.2.1 h.2.2.1 he

/-- Simultaneous control of all modes forming an exponential obstruction. -/
theorem obstruction_frame (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n) (exp (n*r))) :
    ∀ᶠ n in U, Frame q n (S n) t (weight θ) (weight φ) (X n) := by
  obtain ⟨ht,ha,hb⟩ := bottleneck_limit hw hq hU hr hp
  obtain ⟨_,hi,hj⟩ := two_peaks hU hr ht hw.1.2.le hp
  filter_upwards [(eventually_ge_atTop 1000000).filter_mono hU,hp,hi,hj,separated hw hq ha hb]
    with n hn h hi' hj' he
  exact frame hw hq hn h.1 hi' hj' he

/-- Comparing a peak and an exact coherent trial controls the displacement
of the finite ground energy from the scalar energy. -/
theorem Frame.energy (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x) :
    |level q n s x-bottom q t| ≤
      (peakConstant q (margin (weight θ) (weight φ))+width q (weight θ) (weight φ)*bound q)/n := by
  obtain ⟨hn,hm,hd,i,hi,hu⟩ := h
  have hc := (margin_bounds hw).1
  have hb := hw.2.2.2.1.scaled
  have he := peak_lower hn hm hi hc hu
  have hf := coherent_bound hn ⟨hm.time.1,hm.time.2.le⟩ hm.ground hb.1
  have hu' := Set.Ioo_subset_Icc_self (interior hc hu)
  have hh := (abs_le.mp (potential_change q hd hu')).1
  have ht := (abs_le.mp (potential_change q hd hb.1)).2
  have hl := bottom_le q t hu'
  have hp := div_nonneg (peakConstant_pos q hc).le (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le,add_div]
  unfold level at *
  constructor <;> linarith only [he,hf,hh,ht,hl,hp,hb.value]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
