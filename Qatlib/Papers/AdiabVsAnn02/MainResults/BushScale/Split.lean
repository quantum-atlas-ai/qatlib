/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp lower comparison for both separated and coalescing wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Unbounded scaled distance forces the normalized position of the second well. -/
theorem Soft.other (hi : Soft U S (unitScale (separation X₀ Y₀)) X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (hz : ¬Limited U (coord (unitScale (separation X₀ Y₀)) (origin X₀) I)) :
    Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 0) ∧
      Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0) := by
  obtain ⟨u,_,hu,hu'⟩ := hi.split g (twin_cap h) h (Or.inl hv) hs hx hy
  have ht : u ∈ Set.Ioo (0:ℝ) 1 := by
    rcases hu with rfl|rfl
    · exact home_open hv.pos
    exact home_open (hv.pos.trans_le hv.order)
  have hk := hv.scale_limit hs hx hy hu' ht
  have hf := (split_bounds h g.large).2
  obtain ⟨r,hr⟩ := hi.ceiling (twin_basin g h hv hs hx hy)
  have hg := (g.secants hs hv.stop (origin X₀) (fun n => pos n (I n))).mul
    (aspect_bound U (separation X₀ Y₀))
  apply other_scale (r := r) hz hk (hv.scale_pos ht) hg hf
  filter_upwards [hr,h,hi] with n hn h₁ h₂
  exact (split_shape h₁ h₂.1).symm.trans_le hn

/-- The strict comparison in the critical window survives the small row-energy allowance. -/
theorem Soft.exclude_close (hi : Soft U S (unitScale (separation X₀ Y₀)) X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (he : Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 0))
    (hr : Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0))
    (hd : home y-home x ≤ 1/8) : False := by
  have ht := other_shift g h hs hv.stop he hr
  have hu := split_strict g h hv hs hx hy hr hd
  have hk := (split_bounds h g.large).1
  have hf := ((tendsto_const_nhds (x := 7*s/5)).add (hk.error hs hv.stop)).add
    (tendsto_const_nhds (x := 1/1000))
  have ha := hi.estimate g hk.positive (origin X₀)
  suffices 3*s/2 ≤ 7*s/5+0+1/1000 by linarith only [this,hv.time_lower]
  apply le_of_tendsto_of_tendsto ht hf
  filter_upwards [hi,h,hu,ha,hk.positive] with n hl hn hx' h₁ hp
  apply le_trans _ (h₁.trans (add_le_add (add_le_add hx'.le le_rfl) le_rfl))
  rw [potential]
  apply div_le_div_of_nonneg_right _ hp.le
  have hv' := hn.minima.1.trans_le (hn.lower (Set.Ioo_subset_Icc_self (pos_range hl.1)))
  unfold expanded origin
  linarith only [mul_le_mul_of_nonneg_left hv' (size_pos n).le]

/-- All enlarged low layers remain at bounded scaled distance in the split phase. -/
theorem Soft.near_twin (hi : Soft U S (unitScale (separation X₀ Y₀)) X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y)) :
    Limited U (coord (unitScale (separation X₀ Y₀)) (origin X₀) I) := by
  by_contra hz
  obtain ⟨he,hr⟩ := hi.other g h hv hs hx hy hz
  rcases le_or_gt (home y-home x) (1/8) with hd|hd
  · exact hi.exclude_close g h hv hs hx hy he hr hd
  have hh := (((home_limit hy).sub (home_limit hx)).eventually (lt_mem_nhds hd)).mono
    (fun _ ht => ht.le)
  have ht := hi.selected g (twin_cap h) h (Or.inl hv) hs hx hy hh
  have hl := (split_bounds h g.large).1
  have hp := hl.bound.vanish he
  have hf : Tendsto (fun n => pos n (I n)-home (Y₀ n)) U (𝓝 0) := by
    apply hp.congr'
    filter_upwards [hl.positive] with n hn
    rw [offset_eq,mul_div_cancel₀ _ hn.ne']
    rfl
  have hu := tendsto_nhds_unique (ht.sub (home_limit hy)) hf
  linarith only [hu,hd]

/-- At all times with a preterminal split limit, the gap is bounded below
by a positive multiple of the larger of the separation and inverse cube root. -/
theorem split_lower (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hv : Twin s x y) (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y)) :
    Sharp U S (unitScale (separation X₀ Y₀)) :=
  (twin_basin g h hv hs hx hy).sharp fun _ hi => hi.near_twin g h hv hs hx hy

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
