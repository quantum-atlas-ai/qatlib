/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Broader
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cube-root lower comparison throughout the first phase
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

/-- Every symmetric fluctuation scale is bounded by a fixed constant. -/
theorem spring_cap (h : ∀ᶠ n in U, Single (S n) (Z n)) :
    ∀ᶠ n in U, unitScale (spring Z) n ≤ 10 := by
  filter_upwards [h] with n hn
  have he : stiffness (Z n) ≤ 4 := by
    rw [stiffness]
    linarith only [pow_le_one₀ hn.pos.le hn.top (n := 2),pow_le_one₀ hn.pos.le hn.top (n := 4)]
  rw [unitScale,level,spring]
  apply max_le ((core_le_one n).trans (by norm_num))
  apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 10)).mp
  rw [sq_sqrt hn.stable]
  linarith only [he]

/-- Leading localization still holds with the extra trial allowance. -/
theorem Soft.symmetric (hi : Soft U S (unitScale (spring Z)) X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Single (S n) (Z n)) (hv : Single s z)
    (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 (home z)) := by
  obtain ⟨u,hu,hu'⟩ := grid_limit (hi.mono fun _ e => e.1)
  have he := hi.vanish (A := origin Z) g ((h.and g.modes).mono fun _ e => e.1.trial e.2) (spring_cap h)
  have ht := ((valley_limit hs hu').sub (valley_limit hs (home_limit hz))).div
    (tendsto_const_nhds.sub hs) (sub_pos.mpr hv.time.2).ne'
  have hg := tendsto_nhds_unique ht he
  have hm := sub_eq_zero.mp ((div_eq_zero_iff.mp hg).resolve_right (sub_pos.mpr hv.time.2).ne')
  rwa [← hv.unique hu hm]

/-- Every row in the enlarged low set has bounded symmetric displacement. -/
theorem Soft.near_single (hi : Soft U S (unitScale (spring Z)) X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Single (S n) (Z n)) (hv : Single s z)
    (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    Limited U (coord (unitScale (spring Z)) (origin Z) I) := by
  have ht := home_open hv.pos
  obtain ⟨r,hr⟩ := hi.ceiling (single_basin g h hv hs hz)
  obtain ⟨hp,hq⟩ := hv.continuous hs hz (hi.symmetric g h hv hs hz) ht
  have hh := hv.coefficients ht
  have hg := (g.secants hs hv.time.2 (origin Z) (fun n => pos n (I n))).mul
    (aspect_bound U (spring Z))
  apply symmetric_coercive (F := spring Z) (r := r) hp hq hh.1 hh.2 hg
  filter_upwards [hr,h,hi] with n hn h₁ h₂
  exact (symmetric_shape h₁ h₂.1).symm.trans_le hn

/-- All times through the critical point admit a lower bound proportional
to the larger of the square-root stiffness and the inverse cube root. -/
theorem single_lower (g : Setup U S X) (h : ∀ᶠ n in U, Single (S n) (Z n)) :
    Sharp U S (unitScale (spring Z)) := by
  obtain ⟨s,z,hv,hs,hz⟩ := symmetric_limit h
  exact (single_basin g h hv hs hz).sharp fun _ hi => hi.near_single g h hv hs hz

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
