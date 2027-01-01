/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SplitLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Any unbounded displacement must approach the other well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- In the scaled double well, an unbounded displacement with bounded energy
forces the normalized distance to the second well and the width ratio both to vanish. -/
theorem other_scale (hz : ¬Limited U Z) (ha : Tendsto A U (𝓝 a)) (ha' : 0 < a)
    (hg : Limited U G) (hf : Limited U (proportion F))
    (he : ∀ᶠ n in U,
      A n*(Z n*aspect F n-proportion F n)^2/5*Z n^2+G n*Z n ≤ r) :
    Tendsto (fun n => Z n*aspect F n-proportion F n) U (𝓝 0) ∧ Tendsto (aspect F) U (𝓝 0) := by
  have h₀ : ∀ᶠ n in U, 0 ≤ A n*(Z n*aspect F n-proportion F n)^2/5 :=
    (ha.eventually (lt_mem_nhds ha')).mono fun _ e =>
      div_nonneg (mul_nonneg e.le (sq_nonneg _)) (by norm_num)
  have hh := (quadratic_vanish hz hg h₀ he).mul_const 5
  rw [zero_mul] at hh
  have ht : Tendsto (fun n => A n*(Z n*aspect F n-proportion F n)^2) U (𝓝 0) :=
    hh.congr' (Eventually.of_forall fun _ => div_mul_cancel₀ _ (by norm_num))
  have hu := small_square (vanish_cancel ha ha' ht)
  have hb : Limited U (fun n => Z n*aspect F n) :=
    ((limited hu).add hf).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  refine ⟨hu,?_⟩
  apply (hb.vanish (small_inverse hz)).congr'
  filter_upwards [(unlimited hz).eventually (eventually_gt_atTop 0)] with n hn
  have hp := abs_pos.mp hn
  field_simp

/-- Physical version of the forced second-well alternative for a low layer. -/
theorem Low.other (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (hz : ¬Limited U (coord (unitScale (separation X₀ Y₀)) (origin X₀) I)) :
    Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 0) ∧
      Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0) := by
  obtain ⟨u,_,hu,hu'⟩ := hi.split g h (Or.inl hv) hs hx hy
  have ht : u ∈ Set.Ioo (0:ℝ) 1 := by
    rcases hu with rfl|rfl
    · exact home_open hv.pos
    exact home_open (hv.pos.trans_le hv.order)
  have hk := hv.scale_limit hs hx hy hu' ht
  obtain ⟨hd,hf⟩ := split_bounds h g.large
  have hl := split_local g h hv hs hx hy
  have he := hd.upper g hs hv.stop (home_limit hx) (home_open hv.pos) hl
  obtain ⟨r,hr⟩ := hi.ceiling hd hs hv.stop he
  have hg := (g.secants hs hv.stop (origin X₀) (fun n => pos n (I n))).mul
    (aspect_bound U (separation X₀ Y₀))
  apply other_scale (r := r) hz hk (hv.scale_pos ht) hg hf
  filter_upwards [hr,h,hi] with n hn h₁ h₂
  exact (split_shape h₁ h₂.1).symm.trans_le hn

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
