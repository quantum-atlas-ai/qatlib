/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentEvolution
import Qatlib.Papers.AdiabaticFail05.DriverBounds.StructuredDecoupled
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success and runtime of the independent-bit interpolation

For the structured example on page 5 of [FarhiGoldstoneGutmannNagaj2008],
the single-bit excitation probability and the full-register success
probability come from the same ordered evolution. A fixed error budget
can be attained for all positive bit counts with a single square-root
runtime multiplier. Boundedness of `n q(T)` suffices here, without
assuming that sequence converges.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister

open Filter Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Asymptotics Topology Matrix.Norms.L2Operator

/-- Probability of measuring one at the end of the single-site interpolation. -/
def excitation (T : ℝ) : ℝ := BornProb (IndependentBit.path.propagated T 1) true

private theorem excited_coordinate (v : QState Bool) :
    QInner (IndependentBit.path.excited 1) v = v true := by
  rw [IndependentBit.terminal.2]
  simp [QInner, inner_apply, Qatlib.Foundations.PureStateMath.Ket]

private theorem bit_sum (T : ℝ) :
    excitation T + BornProb (IndependentBit.path.propagated T 1) false = 1 := by
  obtain ⟨hs, h₀⟩ := IndependentBit.path.propagated_solves IndependentBit.ham_continuous T
  have hn := IndependentBit.path.normalized hs h₀ (Set.right_mem_Icc.mpr zero_le_one)
  exact (Fintype.sum_bool _).symm.trans (bornProb_sum_eq_one hn)

/-- The true excitation probability admits a runtime-independent
inverse-square envelope. -/
theorem excitation_bound : ∃ C : ℝ, 0 < C ∧ ∀ T > 0, excitation T ≤ C/T^2 := by
  obtain ⟨A, _, hA⟩ := IndependentBit.path.transition_bound
  refine ⟨A^2 + 1, by positivity, fun T ht => ?_⟩
  obtain ⟨hs, h₀⟩ := IndependentBit.path.propagated_solves IndependentBit.ham_continuous T
  have h := (hA T ht _ hs h₀).2
  rw [excited_coordinate] at h
  exact h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg T))

/-- The appendix estimate for the specified single-site experiment. -/
theorem excitation_order : excitation =O[atTop] (fun T => 1/T^2) ∧
    Tendsto excitation atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := excitation_bound
  have h : excitation =O[atTop] fun T => 1/T^2 := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop 0] with T ht
    rw [Real.norm_of_nonneg (show 0 ≤ excitation T from bornProb_nonneg _ _),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/T^2), mul_one_div]
    exact hC T ht
  exact ⟨h, h.trans_tendsto ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0)))⟩

/-- Exact all-zero measurement probability of the full ordered evolution. -/
theorem success_product (n : ℕ) {T : ℝ} (hT : 0 < T) :
    BornProb (run n T T) (ZeroStr n) = (1 - excitation T)^n := by
  have he := run_product n hT (Set.right_mem_Icc.mpr zero_le_one)
  rw [one_mul] at he
  have hb : 1 - excitation T = BornProb (IndependentBit.path.propagated T 1) false := by
    linarith [bit_sum T]
  rw [he, hb]
  simp [BornProb, productState, ZeroStr, norm_pow, pow_right_comm]

/-- For any prescribed error in `(0,1]` one multiplier suffices for
every positive register size and every runtime above the threshold. -/
theorem square_root_success {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ T : ℝ, A * Real.sqrt n ≤ T →
      1 - δ ≤ BornProb (run n T T) (ZeroStr n) := by
  obtain ⟨C, hc, hC⟩ := excitation_bound
  refine ⟨Real.sqrt (C/δ), by positivity, fun n hn T hT => ?_⟩
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hsq := pow_le_pow_left₀ (by positivity) hT 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
    div_mul_eq_mul_div, div_le_iff₀ hδ] at hsq
  rw [success_product n ht]
  refine DriverBounds.constant_success n _ _ (bornProb_nonneg _ _) ?_ ?_ hδ'
  · linarith [bit_sum T, bornProb_nonneg (IndependentBit.path.propagated T 1) false]
  · refine (mul_le_mul_of_nonneg_left (hC T ht) (Nat.cast_nonneg n)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < T^2)]
    linarith only [hsq]

/-- An explicit family of runtimes of order `√n` with success at least
one minus the requested tolerance in the actual experiment. -/
theorem runtime_order {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : ℕ → ℝ, (T =O[atTop] fun n => Real.sqrt (n:ℝ)) ∧
      ∀ n : ℕ, 0 < n → 0 < T n ∧
        1 - δ ≤ BornProb (run n (T n) (T n)) (ZeroStr n) := by
  obtain ⟨A, ha, hA⟩ := square_root_success hδ hδ'
  refine ⟨fun n => A * Real.sqrt n, ?_, fun n hn => ⟨by positivity, hA n hn _ le_rfl⟩⟩
  exact (Asymptotics.isBigO_refl _ _).const_mul_left A

/-- The separate limit observation on page 5. If the expected number
of excited sites tends to a finite `c`, success tends to `exp (-c)`.
The inverse-square upper bound alone supplies no such limit. -/
theorem success_limit {T : ℕ → ℝ} {c : ℝ}
    (ht : ∀ᶠ n in atTop, 0 < T n)
    (hc : Tendsto (fun n => n * excitation (T n)) atTop (𝓝 c)) :
    Tendsto (fun n => BornProb (run n (T n) (T n)) (ZeroStr n)) atTop (𝓝 (Real.exp (-c))) := by
  have he := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => -excitation (T n))
    (t := -c) (by simpa only [mul_neg] using hc.neg)
  refine he.congr' ?_
  filter_upwards [ht] with n hn
  rw [success_product n hn, sub_eq_add_neg]

end Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister
