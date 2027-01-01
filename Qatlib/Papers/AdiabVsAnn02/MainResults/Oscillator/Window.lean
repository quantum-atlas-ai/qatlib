/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Diagonal
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.ScaleLimits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Confinement at all sites along every moving sequence of times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Any critical sequence with finite limiting detuning and an energy shift
above the limiting reserves. -/
structure Window (U : Ultrafilter ℕ) (S : ℕ → ℝ) (α β : ℝ) : Prop where
  /-- Diverging number of ordinary spins. -/
  large : (U : Filter ℕ) ≤ atTop
  /-- The scaled deviation of the time tends to the specified parameter. -/
  offset_limit : Tendsto (fun n => offset n (S n)) U (𝓝 α)
  /-- The same shift works at every possible limiting position. -/
  high : High α β

variable (w : Window U S α β)
include w

/-- The oscillator mesh tends to zero. -/
theorem Window.small : Tendsto mesh U (𝓝 0) := by
  simpa only [mesh,zero_pow (by decide : (2:ℕ) ≠ 0)] using! (core_zero w.large).pow 2

/-- Every such sequence approaches the physical bifurcation time. -/
theorem Window.time : Tendsto S U (𝓝 critical) := by
  have hh := (w.small.mul w.offset_limit).const_add critical
  rw [zero_mul,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun _ => (offset_eq _ _).symm)

/-- The time eventually belongs to the open physical interval. -/
theorem Window.inside : ∀ᶠ n in U, S n ∈ Set.Ioo (0:ℝ) 1 :=
  w.time.eventually (Ioo_mem_nhds split_in.1 split_in.2)

/-- A bounded, converging scaled site has the critical physical limit. -/
theorem Window.position (hx : Tendsto (fun n => point n (I n)) U (𝓝 x)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 center) := by
  have hh := ((core_zero w.large).mul hx).const_sub center
  rw [zero_mul,sub_zero] at hh
  exact hh.congr' (Eventually.of_forall fun _ => (pos_eq _ _).symm)

/-- The inverse field remainder tends to zero. -/
theorem Window.remainder : Tendsto (fun n => mesh n/(1-S n)) U (𝓝 0) := by
  simpa only [zero_div] using!
    w.small.div ((tendsto_const_nhds (x := (1:ℝ))).sub w.time) (sub_pos.mpr split_in.2).ne'

/-- All physical sites eventually enjoy a common quadratic lower bound.
The tail estimate does not assume that the sites stay inside a compact window. -/
theorem Window.coercive :
    ∀ᶠ n in U, ∀ i, i ≤ n → point n i^2+1 ≤ weight n (S n) β i := by
  apply all_choices
  intro I
  by_cases hi : ∀ᶠ n in U, I n ≤ n
  · obtain ⟨u,hu,ht⟩ := compact_limit (hi.mono fun _ h => Set.Ioo_subset_Icc_self (pos_range h))
    have he := reserve_cont w.time ht w.offset_limit split_in hu
    filter_upwards [he.eventually (gt_mem_nhds (w.high u hu)),w.inside,
      w.remainder.eventually (gt_mem_nhds zero_lt_one),(eventually_ge_atTop 1).filter_mono w.large]
      with n hr hs hm hn
    intro hj
    exact le_trans (by linarith only [hm]) (diagonal_lower hn hs hj hr.le)
  have hv := Ultrafilter.eventually_not.mpr hi
  exact hv.mono fun _ h p => (h p).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
