/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Bound
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Grouping
public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Euler

@[expose] public section

/-!
# Automatic proposal budgets for jumps and residual drift
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Mass (normalization freeMass)

variable {x y : ℝ}

/-- Square of the mass on the remaining sites, as a function of the
number of jumps already drawn. -/
def residual (x : ℝ) (r h k : ℕ) :=
  freeMass x (r-k) (h-k) ^ 2

theorem jump_budget (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : r*y ≤ Real.log 2) (h : ℕ) :
    Budget h (prior (r*y) (residual x r h)) (normalization x y r h) := by
  refine budget (by positivity) hs (fun _ => sq_nonneg _) ?_ ?_ h
  · exact pow_pos (zero_lt_one.trans_le (free_ge hx _ _)) _
  · intro k
    exact (pow_le_pow_left₀ (zero_le_one.trans (free_ge hx _ _))
      (free_le hx (Nat.sub_le r k) (Nat.sub_le h k)) 2).trans (normalization_ge hy _ _ _)

theorem drift_budget (hx : 0 ≤ x) (hs : r*x ≤ Real.log 2) (h k : ℕ) :
    Budget h (prior (r*x) (fun _ => 1)) (freeMass x (r-k) (h-k)) :=
  budget (by positivity) hs (fun _ => zero_le_one) zero_lt_one (fun _ => free_ge hx _ _) _

/-- Short physical intervals satisfy both scalar hypotheses without
extra bounds on the number of jumps or the dimensions of the input. -/
theorem short_rates {t : ℝ} (L : Decomposition.Lists D m q)
    (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2) :
    Mass.background L t ∈ Set.Icc (0:ℝ) (t*L.scale) ∧
      r*Mass.background L t ≤ Real.log 2 ∧ r*(t*L.v) ≤ Real.log 2 := by
  have ha : 0 ≤ Mass.background L t :=
    mul_nonneg ht (add_nonneg L.h_nonneg (div_nonneg L.v_nonneg zero_le_two))
  have hb : Mass.background L t ≤ t*L.scale :=
    mul_le_mul_of_nonneg_left (add_le_add_right (half_le_self L.v_nonneg) _) ht
  have hc : t*L.v ≤ t*L.scale :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left L.h_nonneg) ht
  exact ⟨⟨ha,hb⟩,(mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)).trans hs,
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)).trans hs⟩

end Qatlib.Papers.LindbladSim16.MainResults.Draw
