/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Intrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unscaled energy confinement at a low layer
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

/-- The moving home coordinate of a half-angle cotangent. -/
def origin (Z : ℕ → ℝ) (n : ℕ) := home (Z n)

/-- The regularized scale attached to any intrinsic parameter. -/
def unitScale (F : ℕ → ℝ) (n : ℕ) := level n (F n)

/-- A normalized coherent trial at the first well, uniform across both branches. -/
def TrialAt (n : ℕ) (s a : ℝ) (X : Shape) :=
  0 ≤ a ∧ (∀ u ∈ Set.Icc (0:ℝ) 1, valley s a ≤ valley s u) ∧
  energy n s X ≤ expanded n s a+1

/-- The symmetric minimizing product supplies such a trial. -/
theorem Single.trial {X : Shape} (h : Single s z) (g : Band n s X) :
    TrialAt n s (home z) X := by
  have hp := home_open h.pos
  have he := (g.ground.2 _ (joint_norm n (angle z) (angle z))).trans_eq
    (product_energy n h.time.2 h.pos h.pos h.align h.align)
  have hr := radial_bound h.time (show |home z| ≤ 1 by rw [abs_of_pos hp.1];exact hp.2.le)
  exact ⟨hp.1.le,fun _ hu => h.minimum.trans_le (h.lower hu),
    he.trans (by linarith only [hr])⟩

/-- The left split minimum supplies a coherent trial for every size. -/
theorem Twin.trial {X : Shape} (h : Twin s x y) (g : Band n s X) :
    TrialAt n s (home x) X := by
  have hp := home_open (h.pos.trans_le h.order)
  have hr := radial_bound h.time (show |home y| ≤ 1 by rw [abs_of_pos hp.1];exact hp.2.le)
  exact ⟨(home_open h.pos).1.le,fun _ hu => h.minima.1.trans_le (h.lower hu),
    (h.upper g.ground).trans (by linarith only [hr])⟩

/-- An unscaled upper bound at a low layer which is uniform even near the terminal time. -/
theorem Low.unscaled (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, TrialAt n (S n) (A n) (X n)) :
    ∀ᶠ n in U, N n*(valley (S n) (pos n (I n))-valley (S n) (A n)) ∈ Set.Icc (0:ℝ) 4 := by
  filter_upwards [hi,g.times,h,g.small.eventually (gt_mem_nhds zero_lt_one)] with n hl hs ht he
  have hu := pos_range hl.1
  have hh := hl.2.trans (add_le_add ht.2.2 he.le)
  refine ⟨mul_nonneg (size_pos n).le
    (sub_nonneg.mpr (ht.2.1 _ (Set.Ioo_subset_Icc_self hu))),?_⟩
  unfold expanded at hh
  linarith only [hh,(shift_bound hs ht.1).2,(shift_bound hs hu.1.le).1]

/-- The potential difference divided by the transverse parameter vanishes
on every such low layer, including nonuniform approaches to the endpoint. -/
theorem Low.vanish (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, TrialAt n (S n) (A n) (X n)) :
    Tendsto (fun n => (valley (S n) (pos n (I n))-valley (S n) (A n))/(1-S n)) U (𝓝 0) := by
  have hb : Limited U (fun n => N n*(valley (S n) (pos n (I n))-valley (S n) (A n))) :=
    ⟨4,(hi.unscaled g h).mono fun _ he => (abs_of_nonneg he.1).trans_le he.2⟩
  apply (hb.div_top g.field).congr'
  filter_upwards with n
  exact mul_div_mul_left _ _ (size_pos n).ne'

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
