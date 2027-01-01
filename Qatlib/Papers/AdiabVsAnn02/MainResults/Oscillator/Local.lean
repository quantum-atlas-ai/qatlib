/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of the physical diagonal and kinetic coefficient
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

variable (w : Window U S α β)
include w

/-- Actual kinetic coefficient at a moving point in the critical window. -/
theorem Window.kinetic (hx : Tendsto (fun n => point n (I n)) U (𝓝 x)) :
    Tendsto (fun n => tension n (S n) (I n)) U (𝓝 kineticRate) := by
  have hh := (w.position hx).sub (((core_zero w.large).pow 3).div_const 2)
  rw [zero_pow (by decide),zero_div,sub_zero] at hh
  have hl : Tendsto (fun n => drive (S n)) U (𝓝 (drive critical)) :=
    (tendsto_const_nhds.sub w.time).div_const 2
  exact (hl.mul (span_cont hh)).congr' (Eventually.of_forall fun _ => (tension_span _ _ _).symm)

/-- The true diagonal tends to the shifted, tilted quartic at every converging
scaled coordinate. -/
theorem Window.diagonal (hi : ∀ᶠ n in U, I n ≤ n)
    (hx : Tendsto (fun n => point n (I n)) U (𝓝 x)) :
    Tendsto (fun n => weight n (S n) β (I n)) U (𝓝 (potential α x+β)) := by
  have hl := (model_cont w.time (w.position hx) w.offset_limit hx split_in
    (Set.Ioo_subset_Icc_self center_in)).add_const β
  have hh := w.small.div ((span_cont (w.position hx)).pow 3)
    (pow_pos (span_pos center_in) 3).ne'
  rw [zero_div] at hh
  have hp := hl.sub w.remainder
  have hq := hl.add hh
  rw [sub_zero] at hp
  rw [add_zero] at hq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hp hq
  · filter_upwards [w.inside,hi,(eventually_ge_atTop 1).filter_mono w.large] with n hs hu hn
    exact sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (diagonal_error hn hs hu β).1)
  filter_upwards [w.inside,hi,(eventually_ge_atTop 1).filter_mono w.large] with n hs hu hn
  exact sub_le_iff_le_add'.mp (diagonal_error hn hs hu β).2

/-- Every bounded scaled window has uniform coefficient estimates, including
comparison with nearby test points on a different mesh. -/
theorem Window.local_estimate {R : ℝ} (he : 0 < ε)
    (hy : Tendsto Y U (𝓝 0)) :
    ∀ᶠ n in U, ∀ i, i ≤ n → |point n i| ≤ R →
      |tension n (S n) i-kineticRate| ≤ ε ∧
      ∀ y, |y-point n i| ≤ Y n → |weight n (S n) β i-(potential α y+β)| ≤ ε := by
  apply all_choices
  intro I
  by_cases hi : ∀ᶠ n in U, I n ≤ n ∧ |point n (I n)| ≤ R
  · obtain ⟨x,_,hx⟩ := compact_limit (hi.mono fun _ h => abs_le.mp h.2)
    have hk := (w.kinetic hx).eventually (Metric.ball_mem_nhds _ he)
    have ht : ∀ᶠ n in U, ∀ y, |y-point n (I n)| ≤ Y n →
        |weight n (S n) β (I n)-(potential α y+β)| ≤ ε := by
      apply all_choices
      intro Z
      by_cases hz : ∀ᶠ n in U, |Z n-point n (I n)| ≤ Y n
      · have hv := (goes_zero hy hz).add hx
        simp only [zero_add] at hv
        have hq : Tendsto Z U (𝓝 x) :=
          hv.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)
        have hu := (w.diagonal (hi.mono fun _ h => h.1) hx).sub
          (((potential_cont α).tendsto x |>.comp hq).add_const β)
        rw [sub_self] at hu
        have ha := hu.abs
        rw [abs_zero] at ha
        exact (ha.eventually (gt_mem_nhds he)).mono fun _ h _ => h.le
      exact (Ultrafilter.eventually_not.mpr hz).mono fun _ h p => (h p).elim
    filter_upwards [hk,ht] with n h v
    exact fun _ _ => ⟨(Real.dist_eq _ _ ▸ Metric.mem_ball.mp h).le,v⟩
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ h p q => (h ⟨p,q⟩).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
