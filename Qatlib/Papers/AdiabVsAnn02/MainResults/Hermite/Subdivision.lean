/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Uniform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Placing an arbitrary linear trial on the auxiliary spin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- A common origin and subdivision count suffice for an entire scalar grid.
The spacing and the origin are rounded toward the lower physical coordinate. -/
structure Placement (D : Grid) (σ : ℝ) (n l p : ℕ) : Prop where
  /-- At least one interval is used per cell. -/
  count : 0 < p
  /-- Every sampled node is a valid spin index. -/
  valid : l+p*D.last ≤ n
  /-- Approximation of the origin. -/
  start : location n σ l ≤ D.start ∧ D.start < location n σ l+spacing n σ
  /-- Approximation of the width. -/
  width : p*spacing n σ ≤ D.step ∧ D.step < p*spacing n σ+spacing n σ

/-- Integer refinements exist for every sufficiently large size. -/
theorem placements (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (D : Grid) :
    ∀ᶠ n in U, ∃ l p, Placement D σ n l p := by
  filter_upwards [ends hU hs D.start (D.start+D.last*D.step),
    (spacing_zero hU σ).eventually (gt_mem_nhds D.positive)] with n hn hh
  obtain ⟨l,hl,hu⟩ := approximate (spacing_pos n hs) (sub_nonneg.mpr hn.1.le)
  obtain ⟨p,hp,hv⟩ := approximate (spacing_pos n hs) D.positive.le
  have ht : location n σ l = location n σ 0+l*spacing n σ := by simpa using location_add n 0 l σ
  refine ⟨l,p,?_,?_,⟨by linarith only [ht,hl],by linarith only [ht,hu]⟩,⟨hp,hv⟩⟩
  · by_contra! h
    have he : p = 0 := by omega
    rw [he,Nat.cast_zero,zero_mul,zero_add] at hv
    exact lt_asymm hv hh
  apply (location_strict n hs).le_iff_le.mp
  rw [location_add,Nat.cast_mul]
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) D.last),hn.2]

/-- Each sampled site is physical, lies in a bounded coordinate interval, and
has a nearby point of the original coarse cell. -/
theorem Placement.sites (d : Placement D σ n l p) (hs : 0 < σ) (hh : spacing n σ ≤ 1)
    (hi : i < D.last) (hj : j < p) :
    l+(p*i+j) ≤ n ∧ |location n σ (l+(p*i+j))| ≤ D.radius ∧
    ∃ y, |y-D.atIndex i| ≤ D.step ∧ |y-D.atIndex (i+1)| ≤ D.step ∧
      |y-location n σ (l+(p*i+j))| ≤ (D.last+1:ℝ)*spacing n σ := by
  have hh' := Nat.mul_le_mul_left p hi
  rw [Nat.mul_succ] at hh'
  have hv : l+(p*i+j) ≤ l+p*D.last := by omega
  have hm := spacing_pos n hs
  have h₁ : (i:ℝ) ≤ D.last := by exact_mod_cast hi.le
  have h₂ : (j:ℝ) ≤ p := by exact_mod_cast hj.le
  have hj' := (mul_le_mul_of_nonneg_right h₂ hm.le).trans d.width.1
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hm.le
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.last) hm.le
  refine ⟨hv.trans d.valid,?_,D.atIndex i+j*spacing n σ,?_,?_,?_⟩
  · have ha := (location_strict n hs).monotone (Nat.le_add_right l (p*i+j))
    have hb := (location_strict n hs).monotone hv
    rw [location_add n l (p*D.last),Nat.cast_mul] at hb
    have hu := mul_le_mul_of_nonneg_left d.width.1 (Nat.cast_nonneg (α := ℝ) D.last)
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.last) D.positive.le
    unfold Grid.radius
    exact abs_le.mpr ⟨by linarith only [ha,hh,d.start.2,ht,neg_le_abs D.start],
      by linarith only [hb,hu,d.start.1,le_abs_self D.start]⟩
  · rwa [add_sub_cancel_left,abs_of_nonneg hp]
  · unfold Grid.atIndex
    rw [Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hj',D.positive]⟩
  rw [location_add,Nat.cast_add,Nat.cast_mul,Grid.atIndex]
  have ha := mul_le_mul_of_nonneg_left d.width.1 (Nat.cast_nonneg (α := ℝ) i)
  have hb := mul_le_mul_of_nonneg_left d.width.2.le (Nat.cast_nonneg (α := ℝ) i)
  have hc := mul_le_mul_of_nonneg_right h₁ hm.le
  exact abs_le.mpr ⟨by linarith only [ha,d.start.1,he,hm],by linarith only [hb,hc,d.start.2]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
