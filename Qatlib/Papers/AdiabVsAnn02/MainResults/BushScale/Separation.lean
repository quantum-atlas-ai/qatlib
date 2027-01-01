/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform branch selection after enlarging the low set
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

/-- The intrinsic split scale never exceeds one. -/
theorem twin_cap (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) :
    ∀ᶠ n in U, unitScale (separation X₀ Y₀) n ≤ 1 := by
  filter_upwards [h] with n hn
  exact max_le (core_le_one _) ((sub_le_self _ (home_open hn.pos).1.le).trans
    (home_open (hn.pos.trans_le hn.order)).2.le)

/-- Leading-order confinement to one of the exchanged minima with the allowed energy increase. -/
theorem Soft.split (hi : Soft U S D X I) (g : Setup U S X) (ht₀ : ∀ᶠ n in U, D n ≤ 1)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : ClosedTwin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y)) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, (a = home x ∨ a = home y) ∧
      Tendsto (fun n => pos n (I n)) U (𝓝 a) := by
  obtain ⟨u,hu,hu'⟩ := grid_limit (hi.mono fun _ e => e.1)
  obtain ⟨hs₀,hx₀,hy₀,_⟩ := hv.bounds
  have ht := add_pos_of_nonneg_of_pos hx₀ hy₀
  have he := hi.vanish (A := origin X₀) g ((h.and g.modes).mono fun _ e => e.1.trial e.2)
    (ht₀.mono fun _ e => e.trans (by norm_num))
  have hl := he.mul (conjugate_limit hs hu' (split_value_limit hx hy ht))
  rw [zero_mul] at hl
  have hr := ((splitK_limit hs hx hy ht).mul ((dev_limit hu' hx).pow 2)).mul
    ((dev_limit hu' hy).pow 2)
  have hh := tendsto_nhds_unique hr (hl.congr' ((h.and hi).mono fun _ e =>
    e.1.reduced (Set.Ioo_subset_Icc_self (pos_range e.2.1))))
  have hk := splitK_pos hs₀ hx₀ hy₀
  have hm : u = home x ∨ u = home y := by
    rcases mul_eq_zero.mp hh with h₁|h₂
    · exact Or.inl (dev_zero hu (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁).resolve_left hk.ne')))
    exact Or.inr (dev_zero hu (sq_eq_zero_iff.mp h₂))
  exact ⟨u,hu,hm,hu'⟩

/-- A positive separation persists after the allowance is subtracted. -/
theorem Soft.excludes (hi : Soft U S D X I) (g : Setup U S X) (ht₀ : ∀ᶠ n in U, D n ≤ 1)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hd : ∀ᶠ n in U, 1/8 ≤ home (Y₀ n)-home (X₀ n)) :
    ∀ᶠ n in U, 1/250 ≤ shift (S n) (home (Y₀ n))-shift (S n) (pos n (I n))+uniformError n (S n) := by
  filter_upwards [hi,g.modes,h,hd,ht₀,hi.physical g] with n hl hn hh he ht' hu
  have ht := hh.preferred he hn.ground
  have hv := hh.minima.2.trans_le (hh.lower (Set.Ioo_subset_Icc_self (pos_range hl.1)))
  unfold expanded energy at hu
  unfold expanded at ht
  linarith only [ht,hu,ht',mul_le_mul_of_nonneg_left hv (size_pos n).le]

/-- Uniform selection away from the split, including singular limiting parameters. -/
theorem Soft.selected (hi : Soft U S D X I) (g : Setup U S X) (hD : ∀ᶠ n in U, D n ≤ 1)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : ClosedTwin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (hd : ∀ᶠ n in U, 1/8 ≤ home (Y₀ n)-home (X₀ n)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 (home x)) := by
  obtain ⟨a,_,hh,ha⟩ := hi.split g hD h hv hs hx hy
  rcases hh with rfl|rfl
  · exact ha
  have hp : 0 < radial s (home y) := by
    have ha₀ := mul_pos hv.bounds.1 (home_open hv.bounds.2.2.1).1
    exact sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha₀))
  have ht := ((shift_limit hs (home_limit hy) hp).sub (shift_limit hs ha hp)).add g.small
  have he := ge_of_tendsto ht (hi.excludes g hD h hd)
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
