/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.EndEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The moving-row criterion in the singular terminal limit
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

/-- In the terminal limit the same row criterion holds, now in units of
the shrinking transverse span and the squared boundary thickness. -/
theorem Boundary.rows (g : Boundary U S X₀ Y₀ X) (h : Interval U S X I J P)
    (C : ℕ → Fin 2) : BoundedRow U S X I J P C := by
  have ht := g.thick h
  have hl := g.link h C
  have hp : ∀ᶠ n in U, 0 < leftHop n (P n) (S n) (C n) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn he
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hn)).mp he
  have hf := g.setup.link_diff h.valid (g.field_span h) C
  have ha : Limited U (fun n => ((J n:ℝ)-I n)^2/leftHop n (P n) (S n) (C n)) := by
    apply (((g.length_scale h).pow 2).div hl (by norm_num)).congr
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hp] with n hn he
    field_simp
  have hb : Limited U (fun n => ((J n:ℝ)-I n)/leftHop n (P n) (S n) (C n)) := by
    apply ha.le
    filter_upwards [h.length.eventually (eventually_ge_atTop 1),hp] with n hn he
    have hh := zero_le_one.trans hn
    rw [abs_of_nonneg (div_nonneg hh he.le),sq]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh hn) he.le
  apply row_budget (D := fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one) hp _ hf _ hb
  · simpa only [div_one] using g.excess h C
  simpa only [one_mul] using ha

/-- The split criterion includes all moving split parameters up to the
one-sided limit, with no fixed separation or endpoint rate condition. -/
theorem Interval.split_rows (g : Interval U S X I J P)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (C : ℕ → Fin 2) :
    BoundedRow U S X I J P C := by
  obtain ⟨s,x,y,hv,hs,hx,hy⟩ := split_limit h
  rcases hv with hv|⟨rfl,rfl,rfl⟩
  · exact g.after h hv hs hx hy C
  exact Boundary.rows ⟨g.setup,h,hs,hx,hy⟩ g C

/-- The dimensionless criterion holds along every free ultrafilter, for
every varying physical parameter and for both directed branches. -/
theorem all_rows : RowCriterion := by
  intro U S X I J P C g
  have hh := g.setup.times.mono fun _ e => phases e
  rcases Ultrafilter.eventually_or.mp hh with h|h
  · obtain ⟨Z,hz⟩ := select h
    exact g.before hz C
  obtain ⟨X₀,hx⟩ := select h
  obtain ⟨Y₀,hy⟩ := select hx
  exact g.split_rows hy C

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
