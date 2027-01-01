/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# When the two printed scales are attainable for signed pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
open Trajectory
variable {p : ℕ}

/-- At every fixed positive time and precision each printed
scale eventually exceeds one, uniformly in the integer order. -/
theorem large_scales (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ post m t ε ∧ ∀ p : ℕ, 0 < p → 1 ≤ Fock.shape p m t ε := by
  have hR : Tendsto (fun m : ℕ => (m:ℝ)*t/ε) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht).atTop_div_const he
  have ha := Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hR))
  filter_upwards [hR.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop (1/t))] with m hm h
  have hr : 1 ≤ post m t ε := (div_le_iff₀' ht).mp h
  refine ⟨hr,fun p hp => hr.trans ?_⟩
  rw [post,shape_eq p (Nat.cast_nonneg _) ht he]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (integer_lower hp hm)) ht.le
  exact Real.exp_le_exp.mpr ((le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num :
    (1:ℝ) ≤ 2)).trans (exponent_lower hm))

/-- For fixed positive time and precision the exact signed word
satisfies the claimed scales with an absolute outside constant
and has subpower length for every positive exponent. -/
theorem realizable {α : ℝ} (ht : 0 < t) (he : 0 < ε) (ha : 0 < α) :
    Solution (generators 2) t (exactList t) ∧
    (∀ᶠ m : ℕ in atTop, ((exactList t).length : ℝ) ≤ 6 * post m t ε ∧
      ∀ p : ℕ, 0 < p → ((exactList t).length:ℝ) ≤ 6 * Fock.shape p m t ε) ∧
    Tendsto (fun m : ℕ => ((exactList t).length:ℝ) / (m:ℝ)^α) atTop (𝓝 0) := by
  refine ⟨(uniform t).1,?_,tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)⟩
  filter_upwards [large_scales ht he] with m hm
  refine ⟨?_,fun p hp => ?_⟩
  · simpa only [max_eq_right hm.1] using (count 1 m t ε).2.2
  simpa only [max_eq_right (hm.2 p hp)] using (count p m t ε).2.1

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
