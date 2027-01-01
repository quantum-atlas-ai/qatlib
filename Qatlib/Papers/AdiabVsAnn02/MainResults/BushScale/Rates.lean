/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Difference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kinetic and energy limits in the extended terminal interval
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

/-- The ratio between field and span stays bounded. -/
theorem Outer.ratio (h : Outer U S K) :
    Limited U (fun n => (1-S n)/Critical.span (pos n (K n))) := by
  apply ((fixed U 1).div h.span zero_lt_one).congr
  filter_upwards with n
  rw [div_div_eq_mul_div,one_mul]

/-- The increased interval retains a vanishing edge-curvature error. -/
theorem Outer.curve (h : Outer U S K) (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) :
    Tendsto (fun n => curvature n (S n) (pos n (K n))) U (𝓝 0) := by
  have he : Tendsto (fun n => thickness S n^2) U atTop := by
    simpa only [sq] using ht.atTop_mul_atTop₀ ht
  apply ((h.ratio.pow 3).div_top he).congr'
  filter_upwards [g.pair,h.valid] with n hn hk
  have hc := sub_pos.mpr hn.stop
  have hr := span_pos (pos_range hk)
  have hp := size_pos n
  rw [thickness_sq,curvature]
  field_simp

/-- On every extended layer the left coefficient has the same limiting
normalization as at the two natural endpoints. -/
theorem Outer.link (h : Outer U S K) (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) (C : ℕ → Fin 2) :
    Tendsto (fun n => leftHop n (K n) (S n) (C n)/thickness S n^2) U (𝓝 (1/2)) := by
  have he : Tendsto (fun n => thickness S n^2) U atTop := by
    simpa only [sq] using ht.atTop_mul_atTop₀ ht
  apply g.setup.left_limit h.valid (limited (h.curve g ht)) h.ratio C he
  apply h.span.congr'
  filter_upwards [g.pair] with n hn
  have hc := sub_pos.mpr hn.stop
  have hx := size_pos n
  rw [Critical.middle,thickness_sq]
  field_simp

/-- Even past the last low layer the site excess is bounded in original units. -/
theorem Outer.excess (h : Outer U S K) (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) (hk : Limited U (excursion X₀ K)) (C : ℕ → Fin 2) :
    Limited U (fun n => site n (K n) (S n) (C n)-energy n (S n) (X n)) := by
  have hc := g.coefficient h.position
  have hv : Limited U (fun n => N n*(valley (S n) (pos n (K n))-valley (S n) (origin X₀ n))) := by
    apply ((limited hc).mul (hk.pow 2)).le
    exact (g.pair.and h.valid).mono fun n e => e.1.energy_excursion
      (Set.Ioo_subset_Icc_self (pos_range e.2)) n
  have hs : Limited U (fun n => shift (S n) (pos n (K n))) :=
    ⟨1,(g.setup.times.and h.valid).mono fun _ e => abs_le.mpr (shift_bound e.1 (pos_range e.2).1.le)⟩
  have hp : Limited U (fun n => site n (K n) (S n) (C n)-expanded n (S n) (pos n (K n))) := by
    apply ((limited g.setup.small).add (limited (h.curve g ht))).le
    exact (g.setup.modes.and h.valid).mono fun _ e => e.1.path.accuracy e.2 _
  obtain ⟨I,hi⟩ := exists_low g.setup
  have he := hi.reference (A := origin X₀) g.setup
    ((g.pair.and g.setup.modes).mono fun _ e => e.1.trial e.2)
  apply (((hp.add hs).add hv).sub he).congr
  filter_upwards with n
  unfold expanded
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
