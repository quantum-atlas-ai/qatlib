/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Localization with a fixed positive energy allowance near the terminal point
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

/-- Selection of the boundary well for all layers within one thousandth of ground energy. -/
theorem end_position (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I) :
    Tendsto (fun n => pos n (I n)) U (𝓝 0) := by
  have he := (home_limit g.large).sub (home_limit g.small)
  have hd : (1:ℝ)/8 < home 1-home 0 := by norm_num [home]
  have ht := hi.selected g.setup (Eventually.of_forall fun _ => le_rfl) g.pair (Or.inr ⟨rfl,rfl,rfl⟩) g.time g.small g.large
    ((he.eventually (lt_mem_nhds hd)).mono fun _ hn => hn.le)
  simpa [home] using ht

/-- A bounded square-root displacement at every enlarged low layer. -/
theorem end_confined (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I) :
    Limited U (excursion X₀ I) := by
  have he := hi.unscaled (A := origin X₀) g.setup
    ((g.pair.and g.setup.modes).mono fun _ e => e.1.trial e.2) (Eventually.of_forall fun _ => by norm_num)
  have hh := g.coefficient (end_position g hi)
  apply limited_of_sq
  refine ⟨320,?_⟩
  filter_upwards [he,g.setup.field.eventually (eventually_ge_atTop 64),
    g.ratio.eventually (gt_mem_nhds one_lt_two),
    hh.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)),g.pair,hi] with n hn hN hx hk hv hl
  rw [abs_of_nonneg (sq_nonneg _),excursion,mul_pow,sq_sqrt (size_pos n).le]
  exact hv.excursion_bound (Set.Ioo_subset_Icc_self (pos_range hl.1)) hN hx hk.le hn.2

/-- In a bounded-thickness region the scaled square-root coordinate is bounded. -/
theorem end_thin (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I)
    (ht : Limited U (thickness S)) :
    Limited U (fun n => √(N n)*√(pos n (I n))) := by
  have hc := (tendsto_const_nhds (x := 1) |>.sub (end_position g hi)).sqrt
  apply ((end_confined g hi).add ((ht.mul (limited g.ratio)).mul (limited hc))).congr
  filter_upwards [g.pair] with n hn
  have he : thickness S n*(X₀ n/(1-S n)) = √(N n)*X₀ n := by
    rw [thickness,mul_comm (1-S n),mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hn.stop).ne']
  rw [he,excursion,dev]
  ring

/-- Square-root coordinate relative to the field in a growing terminal region. -/
theorem end_root_scale (g : Boundary U S X₀ Y₀ X) (ht : Tendsto (thickness S) U atTop)
    (hz : Tendsto (fun n => pos n (K n)) U (𝓝 0)) (hk : Limited U (excursion X₀ K)) :
    Tendsto (fun n => √(pos n (K n))/(1-S n)) U (𝓝 1) := by
  have hc := ((tendsto_const_nhds (x := 1)).sub hz).sqrt
  have he := (hk.div_top ht).add (g.ratio.mul hc)
  rw [sub_zero,sqrt_one,mul_one,zero_add] at he
  apply he.congr'
  filter_upwards [g.pair] with n hn
  have hr := sqrt_pos.mpr (size_pos n)
  have hp := sub_pos.mpr hn.stop
  rw [excursion,thickness,dev]
  field_simp
  ring


/-- A bound on the chosen row energy excess from the physical trial alone. -/
theorem end_excess (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C) :
    Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/1) := by
  refine ⟨4,?_⟩
  filter_upwards [g.pair,e.data,g.setup.small.eventually (gt_mem_nhds zero_lt_one)]
    with n hh hn ht
  have hv := hn.pin.band
  have hi := hn.right.trans hn.last.1
  have hp := pos_range hi
  have he := hh.trial hv
  have hl := site_lower hv.path.size hi hv.path.time (C n)
  have ha := mul_le_mul_of_nonneg_left (he.2.1 _ (Set.Ioo_subset_Icc_self hp)) (size_pos n).le
  have hb := he.2.2
  unfold expanded at hl hb
  rw [div_one]
  exact abs_le.mpr ⟨by linarith only [ht,ha,hb,hl,(shift_bound hh.time hp.1.le).1,
    (shift_bound hh.time he.1).2],by linarith only [hn.low]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
