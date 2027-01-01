/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.QubitWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured one-bit probability stays below one half at every duration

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

/-- The two coordinate probabilities of the actual qubit sum to one. -/
theorem normalized (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖bit T s true‖^2 + ‖bit T s false‖^2 = 1 := by
  obtain ⟨h,e⟩ := IndependentBit.path.propagated_solves IndependentBit.ham_continuous T
  have hn : Normalized (bit T s) := IndependentBit.path.normalized h e hs
  exact (Fintype.sum_bool _).symm.trans hn

/-- A unit state with zero driver energy has the balanced measurement law. -/
theorem balanced (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hz : kinetic (bit T s) = 0) :
    likelihood (bit T s) = 1/2 := by
  have hx : bit T s false = bit T s true := by
    unfold kinetic at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  have h := normalized T hs
  rw [hx] at h
  unfold likelihood
  linarith

/-- Equal starting amplitudes give zero initial work. -/
theorem initial (T : ℝ) : kinetic (bit T 0) = 0 ∧ work T 0 = 0 := by
  have h : kinetic (bit T 0) = 0 := by
    rw [(solves T).2, kinetic]
    simp [Plus, hadamard_apply_false]
  exact ⟨h, by simp [work, h]⟩

/-- Continuity at the boundaries suffices for the scalar mean-value theorem. -/
theorem continuous (T : ℝ) :
    ContinuousOn (fun s => likelihood (bit T s)) (Icc (0:ℝ) 1) ∧
    ContinuousOn (work T) (Icc (0:ℝ) 1) := by
  have h := continuousOn_pi.mp (solves T).1.continuous
  have ht := h true
  have hf := h false
  have hq := ht.norm.pow 2
  have hp := (hf.sub ht).norm.pow 2
  exact ⟨hq, (continuousOn_const.sub continuousOn_id).mul (hp.div_const 2) |>.add
    (continuousOn_id.mul hq)⟩

/-- For any driving time, even far from adiabatic, the bit probability never
exceeds one half. Apply the mean-value theorem at a maximizing time. -/
theorem bias (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : likelihood (bit T s) ≤ 1/2 := by
  obtain ⟨hc,hw⟩ := continuous T
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  apply le_trans (hm hs)
  rcases hu.1.eq_or_lt with h|h
  · subst u
    exact (balanced T (left_mem_Icc.mpr zero_le_one) (initial T).1).le
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (work T)
    (fun t => likelihood (bit T t) - kinetic (bit T t)) h
    (hw.mono (Icc_subset_Icc_right hu.2))
    (fun t ht => derivative T ⟨ht.1,ht.2.trans_le hu.2⟩)
  have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le, hv.2.le.trans hu.2⟩
  have hm' : likelihood (bit T v) ≤ likelihood (bit T u) := hm hv'
  have hl : likelihood (bit T u) ≤ likelihood (bit T v) - kinetic (bit T v) := by
    rw [he, (initial T).2, sub_zero, sub_zero, le_div_iff₀ h]
    unfold work
    have hp : 0 ≤ kinetic (bit T u) := by unfold kinetic; positivity
    linarith [mul_nonneg (sub_nonneg.mpr hu.2) hp]
  have hp : 0 ≤ kinetic (bit T v) := by unfold kinetic; positivity
  have hz : kinetic (bit T v) = 0 := by linarith
  change likelihood (bit T u) ≤ _
  linarith [balanced T hv' hz]

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
