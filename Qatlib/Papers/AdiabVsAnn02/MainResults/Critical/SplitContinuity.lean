/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SplitLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the split coefficients at regular and singular times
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

/-- Continuity of the reference value, including the limiting pair zero and one. -/
theorem split_value_limit (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (hp : 0 < x+y) :
    Tendsto (fun n => splitValue (X₀ n) (Y₀ n)) U (𝓝 (splitValue x y)) :=
  (tendsto_const_nhds.add (hx.mul hy)).div ((hx.add hy).const_mul 2) (by positivity)

/-- Continuity of the reduced split prefactor with the singular field removed. -/
theorem splitK_limit (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x))
    (hy : Tendsto Y₀ U (𝓝 y)) (hp : 0 < x+y) :
    Tendsto (fun n => splitK (S n) (X₀ n) (Y₀ n)) U (𝓝 (splitK s x y)) :=
  (hs.mul (tendsto_const_nhds.add (hx.mul hy))).div (((hx.add hy).pow 3).const_mul 2)
    (by positivity)

/-- The physical displacement multiplier is positive at every interior position
for each preterminal split pair. -/
theorem Twin.scale_pos (h : Twin s x y) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    0 < doubleScale s x y u := by
  have hs := sub_pos.mpr h.stop
  have hk := splitK_pos (by linarith only [h.time_lower] : 0 < s) h.pos.le
    (h.pos.trans_le h.order)
  have hx := factor_pos hu h.pos.le
  have hy := factor_pos hu (h.pos.le.trans h.order)
  have hc := conjugate_pos h.time (Set.Ioo_subset_Icc_self hu) h.value
  unfold doubleScale
  positivity

/-- The physical displacement multiplier is continuous along moving
preterminal split parameters and interior locations. -/
theorem Twin.scale_limit (h : Twin s x y) (hs : Tendsto S U (𝓝 s))
    (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => doubleScale (S n) (X₀ n) (Y₀ n) (A n)) U
      (𝓝 (doubleScale s x y a)) := by
  have ht := add_pos h.pos (h.pos.trans_le h.order)
  have hc := conjugate_limit hs ha (split_value_limit hx hy ht)
  have hd := conjugate_pos h.time (Set.Ioo_subset_Icc_self hu) h.value
  exact ((((tendsto_const_nhds.sub hs).mul (splitK_limit hs hx hy ht)).mul
    ((factor_limit ha hx hu.1 h.pos.le).pow 2)).mul
      ((factor_limit ha hy hu.1 (h.pos.le.trans h.order)).pow 2)).div hc hd.ne'

/-- Rationalized split identity after dividing by the remaining field.
This normalization is valid up to the last open parameter. -/
theorem Twin.reduced (h : Twin s x y) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (valley s u-valley s (home x))/(1-s)*conjugate s u (splitValue x y) =
      splitK s x y*dev u x^2*dev u y^2 := by
  rw [h.minima.1,div_mul_eq_mul_div,h.form hu,div_eq_iff (sub_pos.mpr h.stop).ne']
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
