/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Trial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two upper endpoint tests control the same interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- Endpoint upper tests on the same occupation vectors have a common
position-space realization for every intermediate quadratic coefficient. -/
theorem interval_ceiling (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hw : B.width = A.width) (hp : 0 < A.width) (ha : A.Above a) (hb : B.Above b)
    (h₀ : ∀ x y, Mode q x y → mass₁ n (x • f+y • g) = 1 ∧ A.form n (x • f+y • g) ≤ E)
    (h₁ : ∀ x y, Mode q x y → mass₁ n (x • f+y • g) = 1 ∧ B.form n (x • f+y • g) ≤ L) :
    Ceiling q n A.width (chord r a b) (chord r E L) := by
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  refine ⟨u,v,?_⟩
  intro x y hm
  have h := hu.combo hv x y
  have l₀ := (ha.ge hp h).trans (h₀ x y hm).2
  have l₁ := (hb.ge (hw.symm ▸ hp) h).trans (h₁ x y hm).2
  rw [hw] at l₁
  rw [h.mass,cost_affine,chord,chord]
  exact ⟨(h₀ x y hm).1,add_le_add (mul_le_mul_of_nonneg_left l₀ (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left l₁ hr.1)⟩

/-- The exact variational level is bounded above on the full real
interval by the line through two upper tests on the same trial family. -/
theorem interval_upper (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : B.width = A.width)
    (hs : 0 < A.width) (ha : A.Above a) (hb : B.Above b)
    (h₀ : A.Trial m q f g E) (h₁ : B.Trial p q f g L) :
    energy q (chord r a b) ≤ chord r E L := by
  by_contra! hh
  obtain ⟨y,hy,he⟩ := exists_between hh
  let δ := y-chord r E L
  have hd : 0 < δ := sub_pos.mpr hy
  have hU := Ultrafilter.of_le (atTop : Filter ℕ)
  apply not_le_of_gt he
  rw [show y = chord r (E+δ) (L+δ) by unfold δ chord;ring]
  apply ceiling_bound hU hs
  filter_upwards [h₀.eventual hU (lt_add_of_pos_right _ hd),
    h₁.eventual hU (lt_add_of_pos_right _ hd)] with n hl hv
  exact interval_ceiling hr hw hs ha hb hl hv

/-- Express a closed interval point as a convex interpolation of the two endpoints. -/
theorem parametrize (h : x ∈ Set.Icc a b) : ∃ r ∈ Set.Icc (0:ℝ) 1, x = chord r a b := by
  rcases (h.1.trans h.2).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [chord];linarith only [he,h.1,h.2]⟩
  have hp := sub_pos.mpr he
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (by linarith only [h.2])⟩,?_⟩
  rw [chord]
  field_simp
  ring

/-- Subtracting the two affine estimates requires only the two endpoint margins. -/
theorem secant_gap {A₀ A₁ B₀ B₁ : ℝ}
    (h₀ : L+A₀ ≤ B₀) (h₁ : L+A₁ ≤ B₁)
    (hu : ∀ r ∈ Set.Icc (0:ℝ) 1, energy false (chord r a b) ≤ chord r A₀ A₁)
    (hv : ∀ r ∈ Set.Icc (0:ℝ) 1, chord r B₀ B₁ ≤ energy true (chord r a b))
    (hx : x ∈ Set.Icc a b) : L ≤ separation x := by
  obtain ⟨r,hr,rfl⟩ := parametrize hx
  have hl := hu r hr
  have hh := hv r hr
  rw [separation]
  unfold chord at hl hh ⊢
  linarith only [hl,hh,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left h₁ hr.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
