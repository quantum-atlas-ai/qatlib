/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Slightly enlarged low sets suffice for the sharp interior estimate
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

/-- Localization at a small positive allowance yields a true gap lower bound
of the same scale as the fluctuation energy. -/
theorem Basin.sharp (h : Basin U S D A X s a)
    (hf : ∀ I, Soft U S D X I → Limited U (coord D A I)) : Sharp U S D := by
  obtain ⟨Y,P,I,J,C,e⟩ := packet h.setup h.scale.positive
  have hl := span_length h.scale (hf P e.sites.1) (hf J e.sites.2.2)
  exact e.corridor (h.corridor e (hf I e.sites.2.1) hl) (span_square h.scale hl)

/-- The enlarged set has the same potential threshold with the
additional explicit allowance of one thousandth. -/
theorem Soft.estimate (hi : Soft U S D X I) (g : Setup U S X) (hd : ∀ᶠ n in U, 0 < D n)
    (A : ℕ → ℝ) :
    ∀ᶠ n in U, potential S D A I n ≤
      cost S D A X n+uniformError n (S n)/D n+1/1000 := by
  filter_upwards [hi,g.modes,hd] with n ⟨hn,b,hb⟩ hh hp
  have ht := site_lower hh.path.size hn hh.path.time b
  rw [potential,cost,← add_div,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [ht,hb]

/-- When the center is regular, the scaled potential stays bounded above
on this enlarged low set. -/
theorem Soft.ceiling (hi : Soft U S D X I) (h : Basin U S D A X s a) :
    ∃ r : ℝ, ∀ᶠ n in U, potential S D A I n ≤ r := by
  obtain ⟨r,hr⟩ := h.ground
  refine ⟨r+2,?_⟩
  filter_upwards [hr,hi.estimate h.setup h.scale.positive A,
    (h.scale.error h.time h.before).eventually (gt_mem_nhds zero_lt_one)] with n hn ht he
  linarith only [(abs_le.mp hn).2,ht,he]

/-- In physical units the potential lies within the trial allowance
and the two uniform row errors. -/
theorem Soft.physical (hi : Soft U S D X I) (g : Setup U S X) :
    ∀ᶠ n in U, expanded n (S n) (pos n (I n)) ≤
      energy n (S n) (X n)+uniformError n (S n)+D n/1000 := by
  filter_upwards [hi,g.modes] with n ⟨hn,b,hb⟩ hh
  linarith only [hb,site_lower hh.path.size hn hh.path.time b]

/-- The extensive energy penalty of these new rows is still bounded
whenever a physical coherent trial exists. -/
theorem Soft.unscaled (hi : Soft U S D X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, TrialAt n (S n) (A n) (X n)) (hd : ∀ᶠ n in U, D n ≤ 10) :
    ∀ᶠ n in U, N n*(valley (S n) (pos n (I n))-valley (S n) (A n)) ∈ Set.Icc (0:ℝ) 4 := by
  filter_upwards [hi.valid,hi.physical g,g.times,h,hd,
    g.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hl hs ht hd' he
  have hu := pos_range hn
  have hh := ht.2.2
  refine ⟨mul_nonneg (size_pos n).le
    (sub_nonneg.mpr (ht.2.1 _ (Set.Ioo_subset_Icc_self hu))),?_⟩
  unfold expanded at hh hl
  linarith only [hh,hl,he,hd',(shift_bound hs ht.1).2,(shift_bound hs hu.1.le).1]

/-- The leading ratio at an enlarged low row still vanishes on a diverging
total transverse scale. -/
theorem Soft.vanish (hi : Soft U S D X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, TrialAt n (S n) (A n) (X n)) (hd : ∀ᶠ n in U, D n ≤ 10) :
    Tendsto (fun n => (valley (S n) (pos n (I n))-valley (S n) (A n))/(1-S n)) U (𝓝 0) := by
  have hb : Limited U (fun n => N n*(valley (S n) (pos n (I n))-valley (S n) (A n))) :=
    ⟨4,(hi.unscaled g h hd).mono fun _ e => (abs_of_nonneg e.1).trans_le e.2⟩
  apply (hb.div_top g.field).congr'
  filter_upwards with n
  exact mul_div_mul_left _ _ (size_pos n).ne'

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
