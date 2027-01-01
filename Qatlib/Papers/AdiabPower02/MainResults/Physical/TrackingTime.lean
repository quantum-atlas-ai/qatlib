/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RegisterFidelity
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ExactDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp order of the time needed for uniform ground-state tracking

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


namespace Bloch

open Motion

open Real
open scoped Topology

/-- The ground-state fidelity remains above the prescribed threshold
all along the interpolation, in the full register. -/
def Tracks (n : ℕ) (T d : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, d ≤ fidelity n T s

/-- Tensor amplification of a one-bit tracking error at an explicit time. -/
theorem dip (n : ℕ) (ht : 0 < T) :
    fidelity n T (observe T) ≤ exp (-(n:ℝ)/(2304*(T+1)^2)) := by
  have hs := Ioo_subset_Icc_self (observe_mem ht)
  have hl : observe T / 8 ≤ leakage T (observe T) := by
    linarith [missed ht,discrepancy T hs]
  have hp : 0 ≤ 1 - leakage T (observe T)^2 := by
    rw [← eq_sub_of_add_eq (parseval T hs)]
    positivity
  have he : (observe T/8)^2 = 1/(2304*(T+1)^2) := by
    unfold observe
    field_simp
    norm_num
  have hq := pow_le_pow_left₀ (div_nonneg hs.1 (by norm_num : (0:ℝ) ≤ 8)) hl 2
  rw [he] at hq
  rw [product n ht hs,show -(n:ℝ)/(2304*(T+1)^2) =
    (n:ℝ)*(-(1/(2304*(T+1)^2))) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ hp (by linarith [add_one_le_exp (-(1/(2304*(T+1)^2)))]) n

/-- Explicit necessary time bound, valid for every finite register. -/
theorem required (ht : 0 < T) (hd : 0 < d) (h : Tracks n T d) :
    (n:ℝ) ≤ 2304 * (-log d) * (T+1)^2 := by
  have he := (h _ (Ioo_subset_Icc_self (observe_mem ht))).trans (dip n ht)
  have hl := (log_le_iff_le_exp hd).mpr he
  rw [le_div_iff₀ (by positivity : 0 < 2304*(T+1)^2)] at hl
  linarith

/-- For every fixed positive threshold all bounded durations eventually fail
the all-times requirement. -/
theorem no_constant (hd : 0 < d) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ T > 0, T ≤ M → ¬ Tracks n T d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2304 * |log d| * (M+1)^2))] with n hn
  intro T ht hm h
  apply hn.not_ge
  refine (required ht hd h).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    (by gcongr) (by positivity) (by positivity)

/-- In particular, exact success at the final time can coexist with arbitrarily
poor tracking at an interior point under *the same* constant delay. -/
theorem endpoint_vs_tracking :
    ∃ T ∈ Ioo (0:ℝ) 12, (∀ n : ℕ, fidelity n T 1 = 1) ∧
      ∀ d > 0, ∀ᶠ n : ℕ in atTop, ¬ Tracks n T d := by
  obtain ⟨T,ht,he⟩ := constant_duration
  refine ⟨T,ht,?_,fun d hd => (no_constant hd T).mono fun _ h => h T ht.1 le_rfl⟩
  intro n
  have hw : leakage T 1 ^ 2 = IndependentRegister.excitation T := by
    rw [leakage,IndependentBit.terminal.2]
    simp [QInner,Qatlib.Foundations.PureStateMath.inner_apply,
      Qatlib.Foundations.PureStateMath.Ket,IndependentRegister.excitation,bit,BornProb]
  rw [product n ht.1 (right_mem_Icc.mpr zero_le_one),hw,
    ← IndependentRegister.success_product n ht.1]
  exact he n

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
