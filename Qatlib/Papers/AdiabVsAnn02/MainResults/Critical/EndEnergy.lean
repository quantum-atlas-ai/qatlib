/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.EndLinks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite energy control across the terminal low interval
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

/-- For any trial well and any low layer the physical energy stays within
a bounded amount of the extensive potential minimum. -/
theorem Low.reference (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, TrialAt n (S n) (A n) (X n)) :
    Limited U (fun n => energy n (S n) (X n)-N n*valley (S n) (A n)) := by
  refine ⟨2,?_⟩
  filter_upwards [hi,g.times,h,g.small.eventually (gt_mem_nhds zero_lt_one)] with n hl hs ht he
  have hu := pos_range hl.1
  have hh := ht.2.2
  have hp := ht.2.1 _ (Set.Ioo_subset_Icc_self hu)
  have hv := hl.2
  unfold expanded at hh hv
  exact abs_le.mpr ⟨by linarith only [hv,he,mul_le_mul_of_nonneg_left hp (size_pos n).le,
    (shift_bound hs hu.1.le).1],by linarith only [hh,(shift_bound hs ht.1).2]⟩

/-- A simple upper bound on the unscaled displacement energy from the
split identity, usable also at very small transverse fields. -/
theorem Twin.energy_excursion (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    |N n*(valley s u-valley s (home x))| ≤
      splitK s x y*dev u y^2*(√(N n)*dev u x)^2 := by
  have he := h.minima.1.trans_le (h.lower hu)
  have hc := (radial_lower s u).trans
    (show radial s u ≤ conjugate s u (splitValue x y) from
      le_add_of_nonneg_left (sub_nonneg.mpr (h.lower hu)))
  have ht := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he)
  rw [h.minima.1,h.form hu] at ht
  rw [abs_of_nonneg (mul_nonneg (size_pos n).le (sub_nonneg.mpr he)),h.minima.1,
    mul_pow,sq_sqrt (size_pos n).le]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.stop)
  linarith only [mul_le_mul_of_nonneg_left ht (size_pos n).le]

/-- The full on-site excess is bounded on the terminal interval. -/
theorem Boundary.excess (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P) (C : ℕ → Fin 2) :
    Limited U (fun n => site n (P n) (S n) (C n)-energy n (S n) (X n)) := by
  have hc := g.coefficient (g.center_zero h)
  have hv : Limited U (fun n => N n*(valley (S n) (pos n (P n))-valley (S n) (origin X₀ n))) := by
    apply ((limited hc).mul ((g.middle h).pow 2)).le
    exact (g.pair.and h.valid).mono fun n e => e.1.energy_excursion
      (Set.Ioo_subset_Icc_self (pos_range e.2)) n
  have hs : Limited U (fun n => shift (S n) (pos n (P n))) :=
    ⟨1,(g.setup.times.and h.valid).mono fun _ e => abs_le.mpr (shift_bound e.1 (pos_range e.2).1.le)⟩
  have hp : Limited U (fun n => site n (P n) (S n) (C n)-expanded n (S n) (pos n (P n))) := by
    apply ((limited g.setup.small).add (limited (g.curve h))).le
    exact (g.setup.modes.and h.valid).mono fun _ e => e.1.path.accuracy e.2 _
  have he := h.left.reference (A := origin X₀) g.setup
    ((g.pair.and g.setup.modes).mono fun _ e => e.1.trial e.2)
  apply (((hp.add hs).add hv).sub he).congr
  filter_upwards with n
  unfold expanded
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
