/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniqueness and quadratic growth at the true limiting bush minimizer

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- From three strict reference-level tests, uniform regularity on the
entire band follows by the two-sided Rayleigh comparisons. -/
theorem regular_all : ∀ᶠ n in atTop, ∀ a, Band a → ∀ P : Doublet n a, Regular P := by
  have hh : energy true sample < 0.48 := by linarith only [sample_high]
  have hf : energy false sample < energy false sample+0.001 := by linarith
  have ht : energy true sample-0.001 < energy true sample := by linarith
  filter_upwards [spin_upper_atTop sample_band hh,spin_upper_atTop sample_band hf,
    spin_lower_atTop sample_band ht,eventually_ge_atTop 1] with n hu hv hw hn a ha P
  let Q := states n hn sample
  have hq : Q.val true ≤ 0.49 := by linarith only [hu Q]
  have hd := band_diameter sample_band ha
  have hp : P.val true ≤ 0.49 := by
    linarith only [P.transport Q hn sample_band hq true,hd,hu Q]
  refine ⟨hn,ha,hp,?_⟩
  have he := SectionTest.leading_interval.1.trans (leading_upper sample)
  rw [Hermite.separation] at he
  have hl := Q.transport P hn ha hp true
  rw [abs_sub_comm sample a] at hl
  linarith only [hd,hv Q,hw Q,he,hl,P.transport Q hn sample_band hq false]

/-- The sequence required for the divided differences now has an unconditional
construction, with one additional bond to avoid a one-site exception. -/
def realSequence : Sequence where
  count n := n+1
  pair n a := states (n+1) (by omega) a
  regular a ha := ((tendsto_add_atTop_nat 1).eventually regular_all).mono
    fun _ h => h _ ha _
  limit a ha := delta_limit (tendsto_add_atTop_nat 1)
    (fun n => states (n+1) (by omega) a) ha

/-- Quantitative separation of the exact scalar optimum in the quadratic coordinate. -/
theorem growth (ha : Hermite.separation a = leading) (hb : Band b) :
    leading+0.0064*(b-a)^2 ≤ Hermite.separation b :=
  realSequence.growth ha hb

/-- There is a unique optimal scaled time in the leading-order problem. -/
theorem unique_offset : ∃! α, splitting α = leading := by
  obtain ⟨α,hα,_⟩ := leading_attained
  exact ⟨α,hα,fun _ h => realSequence.unique_time hα h⟩

/-- There is also a unique minimizing quadratic coefficient. -/
theorem unique_coefficient : ∃! a, Hermite.separation a = leading := by
  obtain ⟨α,hα,_⟩ := leading_attained
  have ha : Hermite.separation (secondPower*α) = leading := by rwa [separation_eq,time_value]
  exact ⟨_,ha,fun _ h => realSequence.unique ha h⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
