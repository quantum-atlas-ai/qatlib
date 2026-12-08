/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCoherentPower
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscalePowerReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm.SamplingParameters

@[expose] public section

/-!
# Action-oracle query growth of the source sampling schedule

[Kitaev1995], Section 4. With the original `n + 4` independent
registers and the source per-coordinate error, the actual signed
action calls used for the measured power queries are bounded by
an explicit constant times `k * n^2 * (1 + log (k*n))`.
The ordinary gates of the orthogonal data and address words
are tracked separately from the calls.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The addressed NOT/CNOT overhead of the actual action powers
scales linearly in the memory width per trial and makes no further
query charges. -/
theorem asp_action_trial_ordinary_total (k n r l s m : ℕ) :
    (∑ _ : Fin m, ∑ _ : Fin k, ∑ _ : Fin l, ∑ _ : Fin (s+s),
      GateCount (LiftCircuit (aspActionPowerWord k n r))) = 2*m*k*l*s*(3*n+2) := by
  simp only [gateCount_liftCircuit, (asp_action_power_word_cost k n r).2.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring

/-- For the original error budget, the number of actual signed
action-oracle uses is bounded by the explicit Section 4 growth rate.
The displayed sum charges the two-query word once for each source
trial on each independent register. -/
theorem asp_action_trial_source_budget (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l (aspEpsilon k n)
    let C := 36/(Real.sin (Real.pi*(1/16)))^2
    (((∑ _ : Fin (aspSampleCount n), ∑ _ : Fin k, ∑ _ : Fin l, ∑ _ : Fin (s+s),
      QueryCount (LiftCircuit (aspActionPowerWord k n (2^(2*n))))) : ℕ) : ℝ) ≤
        40*(k : ℝ)*(n : ℝ)^2*(1+C*(Real.log 240+2*Real.log ((k : ℝ)*(n : ℝ)))) := by
  let l := (2*n-2)+1
  let m := aspSampleCount n
  let ε := aspEpsilon k n
  let s := multiscalePhaseSamples l ε
  let C := 36/(Real.sin (Real.pi*(1/16)))^2
  have hl : 0 < l := by dsimp [l]; omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm4 : (4 : ℝ) ≤ m := by unfold m aspSampleCount; push_cast; linarith
  have hml : (m : ℝ) ≤ 5*(n : ℝ) := by unfold m aspSampleCount; push_cast; linarith
  have hll : (l : ℝ) ≤ 2*(n : ℝ) := by
    norm_cast
    dsimp [l]
    omega
  have hε : 0 < ε := aspEpsilon_pos hk
  have hε1 : ε < 1 := by
    change (6*(k : ℝ)*(m : ℝ))⁻¹ < 1
    rw [inv_lt_one₀ (by positivity)]
    have hh : (m : ℝ) ≤ (k : ℝ)*(m : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hkR (show (0 : ℝ) ≤ m by positivity)
    linarith
  have harg : 0 < 4*(l : ℝ)/ε := by positivity
  have hkn : (0 : ℝ) < (k : ℝ)*(n : ℝ) := by positivity
  have harg_le : 4*(l : ℝ)/ε ≤ 240*((k : ℝ)*(n : ℝ))^2 := by
    calc
      _ = 24*(l : ℝ)*(k : ℝ)*(m : ℝ) := by
        change 4*(l : ℝ)/(6*(k : ℝ)*(m : ℝ))⁻¹ = _
        rw [div_inv_eq_mul]
        ring
      _ ≤ 24*(2*(n : ℝ))*(k : ℝ)*(5*(n : ℝ)) := by gcongr
      _ = 240*(k : ℝ)*(n : ℝ)^2 := by ring
      _ ≤ _ := by
        have hk2 : (k : ℝ) ≤ (k : ℝ)^2 := by
          simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hkR
            (show (0 : ℝ) ≤ k by positivity)
        calc
          _ ≤ 240*(k : ℝ)^2*(n : ℝ)^2 := by gcongr
          _ = _ := by ring
  have hlog : Real.log (4*(l : ℝ)/ε) ≤ Real.log 240+2*Real.log ((k : ℝ)*(n : ℝ)) := by
    refine (Real.log_le_log harg harg_le).trans_eq ?_
    rw [Real.log_mul (by norm_num : (240 : ℝ) ≠ 0) (pow_ne_zero _ hkn.ne'), Real.log_pow]
    norm_num
  have hT : (s : ℝ) ≤ 1+C*(Real.log 240+2*Real.log ((k : ℝ)*(n : ℝ))) := by
    have hs := multiscale_phase_samples_log_bound l hl ε hε hε1
    change (s : ℝ) ≤ 1+C*Real.log (4*(l : ℝ)/ε) at hs
    have hC : 0 ≤ C := by positivity
    exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hC))
  change ((∑ _ : Fin m, ∑ _ : Fin k, ∑ _ : Fin l, ∑ _ : Fin (s+s),
    QueryCount (LiftCircuit (aspActionPowerWord k n (2^(2*n)))) : ℕ) : ℝ) ≤ _
  rw [asp_action_trial_query_total]
  push_cast
  calc
    _ ≤ 4*(5*(n : ℝ))*(k : ℝ)*(2*(n : ℝ))*
        (1+C*(Real.log 240+2*Real.log ((k : ℝ)*(n : ℝ)))) := by gcongr
    _ = _ := by ring

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
