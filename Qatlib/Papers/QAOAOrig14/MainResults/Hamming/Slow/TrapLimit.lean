/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The prefix error tends to zero for every growing subexponential duration
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- A growing physical run with zero exponential rate. -/
def SlowDuration (T : ℕ → ℝ) : Prop :=
  Tendsto T atTop atTop ∧ Tendsto (fun n => log (T n)/n) atTop (𝓝 0)

private theorem floor_rate (hn : 10000 ≤ n) :
    decayRate^(n/100) ≤ exp (-(n:ℝ)/20400000) := by
  have hp : decayRate ≤ exp (-1/200000) := by
    unfold decayRate
    linarith only [add_one_le_exp (-1/200000)]
  have hx : (n:ℝ) ≤ 102*((n/100:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 102*(n/100) by omega)
  refine (pow_le_pow_left₀ decay_bounds.1.le hp _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hx]

/-- Any fixed polynomial factor is absorbed by the interface decay. -/
theorem polynomial_leak (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*leak n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (k+3)
    (exp_pos (-1/20400000)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by positivity) (leak_nonneg n)
  · filter_upwards [eventually_ge_atTop 10000] with n hn
    rw [leak,← exp_nat_mul,pow_add]
    have he : (n:ℝ)*(-1/20400000) = -n/20400000 := by ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (floor_rate hn)
      (show 0 ≤ (n:ℝ)^k*(n:ℝ)^3 by positivity)]

/-- Even after multiplication by the entire physical duration, the
boundary leakage tends to zero for every growing subexponential run. -/
theorem SlowDuration.vanish (hT : SlowDuration T) :
    Tendsto (fun n => T n*leak n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (exp_pos (-1/40800000)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul 2
  rw [mul_zero] at h
  have ht := hT.1.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [ht] with n hn
    exact mul_nonneg hn.le (leak_nonneg n)
  filter_upwards [eventually_ge_atTop 10000,ht,
    hT.2.eventually (ge_mem_nhds (show (0:ℝ) < 1/40800000 by norm_num))] with n hn hp hl
  have hn' : 0 < n := by omega
  have hx := (div_le_iff₀ (show 0 < (n:ℝ) by positivity)).mp hl
  have he : T n*decayRate^(n/100) ≤ exp (-1/40800000)^n := by
    refine (mul_le_mul_of_nonneg_left (floor_rate hn) hp.le).trans ?_
    rw [← exp_nat_mul,← exp_log hp,← exp_add,exp_le_exp]
    linarith only [hx]
  rw [leak]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)^3 by positivity)]

/-- Every error on the exact fixed prefix vanishes, without any
polynomial lower restriction on the growth of the duration. -/
theorem SlowDuration.prefix (hT : SlowDuration T) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => prefixError n δ (T n)) atTop (𝓝 0) := by
  have h := ((hT.vanish.const_mul (1-δ)).add
    ((polynomial_leak 3).const_mul (12/δ+21))).add
    ((tendsto_const_nhds (x := budget δ)).div_atTop
      (hT.1.const_mul_atTop (sub_pos.mpr hδ.2)))
  have h₀ := ((tendsto_const_nhds (x := (400:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).sqrt
  have he := h.add h₀
  simp only [mul_zero,zero_add,sqrt_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  unfold prefixError
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
