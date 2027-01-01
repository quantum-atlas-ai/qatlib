/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SplitExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving rows in the entire preterminal split phase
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

/-- Low layers remain within bounded scaled distance of the first well.
For widely separated wells this uses the uniform coherent-state margin,
and for coalescing wells it uses the localized physical row test. -/
theorem Low.near_twin (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y)) :
    Limited U (coord (unitScale (separation X₀ Y₀)) (origin X₀) I) := by
  by_contra hz
  obtain ⟨he,hr⟩ := hi.other g h hv hs hx hy hz
  rcases le_or_gt (home y-home x) (1/8) with hd|hd
  · exact hi.exclude_close g h hv hs hx hy he hr hd
  have hh := (((home_limit hy).sub (home_limit hx)).eventually (lt_mem_nhds hd)).mono
    (fun _ ht => ht.le)
  have ht := hi.selected g h (Or.inl hv) hs hx hy hh
  have hl := (split_bounds h g.large).1
  have hp := hl.bound.vanish he
  have hf : Tendsto (fun n => pos n (I n)-home (Y₀ n)) U (𝓝 0) := by
    apply hp.congr'
    filter_upwards [hl.positive] with n hn
    rw [offset_eq,mul_div_cancel₀ _ hn.ne']
    rfl
  have hu := tendsto_nhds_unique (ht.sub (home_limit hy)) hf
  linarith only [hu,hd]

/-- The moving-row criterion in the split phase with any nonterminal
limiting parameter, allowing the two wells to coalesce. -/
theorem Interval.after (g : Interval U S X I J P)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (C : ℕ → Fin 2) : BoundedRow U S X I J P C := by
  have hd := (split_bounds h g.setup.large).1
  exact g.interior hd hs hv.stop (home_limit hx) (home_open hv.pos) C
    (split_local g.setup h hv hs hx hy)
    (g.left.near_twin g.setup h hv hs hx hy) (g.right.near_twin g.setup h hv hs hx hy)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
