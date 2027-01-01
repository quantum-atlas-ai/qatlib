/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CornerScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exponential physical-time obstruction for the cost in equation (5)

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open Real
open scoped Topology

/-- Any fixed positive success threshold forces the run out of the short regime. -/
theorem beyond (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ T > 0, d ≤ success (perturbedPot (n := n)) T →
      (n:ℝ)^3 < T := by
  filter_upwards [eventually_ge_atTop 1,
    decays.1.eventually (gt_mem_nhds (sqrt_pos.mpr hd))] with n hn he
  intro T ht hs
  exact lt_of_not_ge fun h => not_lt.mpr
    ((sqrt_le_sqrt hs).trans (short_bound hn ht h)) he

/-- For fixed target probability, all sufficiently large instances of equation
(5) require physical time of order at least 2ⁿ/n. The clock is linear and the
initial vector is the uniform state. Only the final measurement is constrained. -/
theorem point_time (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ T > 0, d ≤ success (perturbedPot (n := n)) T →
      (sqrt d/4) * ((2:ℝ)^n / n) ≤ T := by
  obtain ⟨B,_,hB⟩ := after
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hp : 0 < sqrt d/2 := by positivity
  filter_upwards [eventually_ge_atTop 100,beyond hd,htend.eventually (eventually_ge_atTop B),
    decays.2.eventually (gt_mem_nhds hp)] with n hn h1 h2 h3
  intro T ht hs
  have hh := h1 T ht hs
  have he := (sqrt_le_sqrt hs).trans
    ((hB T (h2.trans hh.le) n hn).trans (long_bound (by omega) hh.le))
  have hw : sqrt d/2 ≤ T*((n:ℝ)+1)*(1/2:ℝ)^n := by linarith
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at hw
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpos : 0 < (n:ℝ) := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hn' ht.le]

/-- In particular, the inverse-square scale stated on page 9 follows for
the actual trajectory without imposing the paper's gap rule. -/
theorem printed_scale (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ T > 0, d ≤ success (perturbedPot (n := n)) T →
      (sqrt d/4) * ((2:ℝ)^n / (n:ℝ)^2) ≤ T := by
  filter_upwards [eventually_ge_atTop 1,point_time hd] with n hn h
  intro T ht hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine le_trans ?_ (h T ht hs)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hp (by nlinarith)) (by positivity)

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
