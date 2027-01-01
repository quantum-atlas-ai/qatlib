/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Smooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Negligible row remainders at the selected energy scale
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

/-- At preterminal limiting times the uniform error is smaller than
even the smallest allowed energy scale. -/
theorem Scale.error (h : Scale U D) (hs : Tendsto S U (𝓝 s)) (ht : s < 1) :
    Tendsto (fun n => uniformError n (S n)/D n) U (𝓝 0) := by
  have hh := (fixed U 2).div (tendsto_const_nhds.sub hs) (sub_pos.mpr ht)
  have he := h.root_mesh.add (hh.vanish h.mesh)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [h.positive,hs.eventually (gt_mem_nhds ht)] with n hd ht'
  have hn := size_pos n
  have hc := sub_pos.mpr ht'
  have hr := sqrt_pos.mpr hn
  rw [uniformError,add_div]
  congr 1
  field_simp

/-- At an interior limiting position the remaining curvature cost
is also negligible compared with the selected energy scale. -/
theorem Scale.curve (h : Scale U D) (hs : Tendsto S U (𝓝 s))
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => curvature n (S n) (A n)/D n) U (𝓝 0) := by
  have hh := (limited (tendsto_const_nhds (x := 1) |>.sub hs)).div
    ((span_limit ha).pow 3) (pow_pos (span_pos hu) _)
  apply (hh.vanish h.mesh).congr'
  filter_upwards [h.positive,(span_limit ha).eventually (lt_mem_nhds (span_pos hu))] with n hd hr
  have hp : 0 < span (A n) := hr
  have hn := size_pos n
  unfold curvature
  field_simp

/-- A physical row differs from its expansion by at most the two explicit errors. -/
theorem Regular.accuracy (h : Regular n s) (hi : i ≤ n) (c : Fin 2) :
    |site n i s c-expanded n s (pos n i)| ≤ uniformError n s+curvature n s (pos n i) := by
  have hp : 0 ≤ curvature n s (pos n i) :=
    div_nonneg (sub_nonneg.mpr h.time.2.le)
      (mul_nonneg (size_pos n).le (pow_nonneg (span_pos (pos_range hi)).le _))
  exact abs_le.mpr ⟨by linarith only [site_lower h.size hi h.time c,hp],
    by linarith only [site_upper h.size hi h.time c]⟩

/-- The conjugated row admits the same two-term expansion at arbitrary
moving interior layers. -/
theorem Scale.site_error (h : Scale U D) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1)
    (C : ℕ → Fin 2) :
    Tendsto (fun n => (site n (I n) (S n) (C n)-expanded n (S n) (pos n (I n)))/D n)
      U (𝓝 0) := by
  have hh := (h.error hs ht).add (h.curve hs ha hu)
  rw [zero_add] at hh
  apply goes_zero hh
  filter_upwards [g.modes,hi,h.positive] with n hn he hd
  rw [abs_div,abs_of_pos hd,← add_div]
  exact div_le_div_of_nonneg_right (hn.path.accuracy he _) hd.le

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
