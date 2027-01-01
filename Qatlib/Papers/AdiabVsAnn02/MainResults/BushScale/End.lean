/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant lower bound throughout the limiting terminal regimes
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

/-- An extended interval of diverging thickness satisfies the weighted
path comparison with the thickness squared as kinetic scale. -/
theorem wide_lower (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Tendsto (thickness S) U atTop) : Sharp U S (fun _ => 1) := by
  let G := fun n => thickness S n^2
  have hp := ht.eventually (eventually_gt_atTop 0)
  have hg : ∀ᶠ n in U, 0 < G n := hp.mono fun _ hn => sq_pos_of_pos hn
  have hl := wide_span g e ht
  have hh : Limited U (fun n => 1*length (P n) (J n)^2/G n) := by
    apply (hl.pow 2).congr
    exact Eventually.of_forall fun _ => by simp [div_pow,G]
  have hi := e.sites.2.1
  have hb : ∀ᶠ n in U, Beyond I J n ∈ Set.Icc (I n) (Beyond I J n) :=
    (beyond_start (e.data.mono fun _ v => v.right)).mono fun _ v => ⟨v.2,le_rfl⟩
  have hk := e.step_distance hp hl hb
  have hv := wide_outer g ht hi hk
  apply e.corridor (a := 1/2) _ hh
  refine ⟨hv.valid,hg,by norm_num,?_,e.square hg hh,?_,?_⟩
  · apply root_loss g.setup
    have hr := end_root_scale g ht (end_position g hi) (end_confined g hi)
    apply ((limited hr).mul (limited (end_position g hi).sqrt)).congr
    filter_upwards [hi.valid] with n hn
    rw [div_mul_eq_mul_div,mul_self_sqrt (pos_range hn).1.le]
  · apply (limited (hk.div_top ht)).congr
    filter_upwards [hp] with n hn
    unfold G
    field_simp
  intro K B hK
  have hd := e.step_distance hp hl hK
  have hu := wide_outer g ht hi hd
  refine ⟨hu.link g ht B,g.setup.link_diff hu.valid hu.ratio B,?_⟩
  simpa only [div_one] using hu.excess g ht (wide_excursion g ht hi hd) B

/-- Along every one-sided terminal sequence with diverging total field
the actual ordered gap is bounded below by a positive constant. -/
theorem terminal_lower (g : Boundary U S X₀ Y₀ X) : Sharp U S (fun _ => 1) := by
  obtain ⟨Y,P,I,J,C,e⟩ := packet (D := fun _ => 1) g.setup (Eventually.of_forall fun _ => zero_lt_one)
  by_cases h : Limited U (thickness S)
  · exact bounded_width g e h
  have ht := unlimited_pos (F := thickness S) (g.pair.mono fun _ hv =>
    mul_nonneg (sub_nonneg.mpr hv.stop.le) (sqrt_nonneg _)) h
  exact wide_lower g e ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
