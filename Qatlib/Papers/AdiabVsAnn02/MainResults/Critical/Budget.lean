/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.EnergyBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two dimensionless estimates for a moving intermediate row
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

/-- It suffices to bound the drift, the energy excess in its natural units,
and the squared physical separation times the energy unit divided by the link.
Only the directions of the true links at the row being tested are involved. -/
theorem row_budget (hd : ∀ᶠ n in U, 0 < D n)
    (hl : ∀ᶠ n in U, 0 < leftHop n (P n) (S n) (C n))
    (he : Limited U (fun n => (site n (P n) (S n) (C n)-energy n (S n) (X n))/D n))
    (hf : Limited U (fun n => leftHop n (P n) (S n) (C n)-rightHop n (P n) (S n) (C n)))
    (ha : Limited U (fun n => D n*((J n:ℝ)-I n)^2/leftHop n (P n) (S n) (C n)))
    (hb : Limited U (fun n => ((J n:ℝ)-I n)/leftHop n (P n) (S n) (C n))) :
    BoundedRow U S X I J P C := by
  obtain ⟨r,hr⟩ := he.mul ha
  obtain ⟨t,ht⟩ := hf.abs.mul hb
  refine ⟨max r t,?_⟩
  filter_upwards [hr,ht,hd,hl] with n h₁ h₂ hp hq
  refine ⟨hq,?_,?_⟩
  · have hx := (le_abs_self _).trans (h₁.trans (le_max_left r t))
    have hh {a b c l : ℝ} (hb : 0 < b) (hl : 0 < l)
        (hx : a/b*(b*c^2/l) ≤ max r t) : a*c^2 ≤ max r t*l := by
      rwa [← div_le_iff₀ hl,show a*c^2/l = a/b*(b*c^2/l) by field_simp]
    exact hh hp hq hx
  rw [← div_le_iff₀ hq,mul_div_assoc,abs_sub_comm]
  exact (le_abs_self _).trans (h₂.trans (le_max_right r t))

/-- The scaled distance of the two low layers controls their dimensionless
kinetic cost at an interior row. -/
theorem Scale.between_cost (h : Scale U D)
    (hi : Limited U (coord D A I)) (hj : Limited U (coord D A J))
    (hl : Tendsto (fun n => F n/N n) U (𝓝 a)) (ha : 0 < a) :
    Limited U (fun n => D n*((J n:ℝ)-I n)^2/F n) := by
  have ht := ((hi.sub hj).pow 2).div (hl.const_mul 5) (by positivity)
  apply ht.congr
  filter_upwards [h.positive,hl.eventually (lt_mem_nhds ha)] with n hd hh
  have hn := size_pos n
  have hf := (div_pos_iff_of_pos_right hn).mp hh
  rw [← coord_difference hd I J A]
  field_simp
  linarith only [congrArg (fun v => (coord D A I n-coord D A J n)^2*v)
    (width_identity n hd)]

/-- The linear separation divided by an extensive kinetic coefficient is bounded. -/
theorem Interval.between_drift (h : Interval U S X I J P)
    (hl : Tendsto (fun n => F n/N n) U (𝓝 a)) (ha : 0 < a) :
    Limited U (fun n => ((J n:ℝ)-I n)/F n) := by
  have hh : Limited U (fun n => ((J n:ℝ)-I n)/N n) := by
    refine ⟨1,?_⟩
    filter_upwards [h.right,h.inside] with n hn hi
    have hu : (J n:ℝ) ≤ n := by exact_mod_cast hn.1
    have hv : (I n:ℝ) ≤ J n := by exact_mod_cast (hi.1.trans hi.2).le
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hv) (size_pos n).le),div_le_one (size_pos n),N]
    linarith only [hu,Nat.cast_nonneg (α := ℝ) (I n)]
  apply (hh.div hl ha).congr
  filter_upwards [hl.eventually (lt_mem_nhds ha)] with n hv
  have hn := size_pos n
  have hf := (div_pos_iff_of_pos_right hn).mp hv
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
