/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual success bounds without an inverse-gap criterion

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

/-- The target event consists of all global minimizers. -/
def targets (f : Reg n → ℝ) : Finset (Reg n) := by
  classical
  exact Finset.univ.filter (fun x => ∀ y, f x ≤ f y)

/-- Physical, total terminal success probability, including tied minima. -/
def success (f : Reg n → ℝ) (T : ℝ) := chance (targets f) (driven f T T)

/-- A negative-cost string forces every minimizing assignment into the high-weight region. -/
theorem target_high (ha : Tail.Agrees f ε) {y : Reg n} (hy : f y < 0) :
    targets f ⊆ Tail.high n ε := by
  intro x hx
  have h : f x ≤ f y := (Finset.mem_filter.mp hx).2 y
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, lt_of_not_ge fun hn => ?_⟩
  rw [ha x hn] at h
  exact (show 0 ≤ weightPot x from Nat.cast_nonneg _).not_gt (h.trans_lt hy)

/-- The reference experiment has exponentially small amplitude in the modified rows. -/
theorem high_amplitude (n : ℕ) (hT : 0 < T) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) T) :
    Real.sqrt (chance (Tail.high n ε) (IndependentRegister.run n T t)) ≤
      Real.exp (-(n:ℝ)*ε^2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [sq, ← Real.exp_add, show -(n:ℝ)*ε^2 + -n*ε^2 = -2*n*ε^2 by ring]
  exact trajectory_tail n hT he ht

/-- The state separation is small at the observation time up to a linear factor in total time. -/
theorem deviation (ha : Tail.Agrees f ε) (hc : Tail.Controlled f M)
    (he : 0 ≤ ε) (hT : 0 < T) :
    Real.sqrt (nrmSq (driven f T T - IndependentRegister.run n T T)) ≤
      T * (M * Real.exp (-(n:ℝ)*ε^2)) := by
  have hm := (abs_nonneg _).trans (hc (ZeroStr n))
  refine displacement f hT (by positivity) fun t ht => ?_
  have hs : t/T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1.le hT.le, (div_le_one hT).mpr ht.2.le⟩
  exact (action_bound ha hc hs _).trans
    (mul_le_mul_of_nonneg_left (high_amplitude n hT he (Ioo_subset_Icc_self ht)) hm)

/-- A necessary-time estimate for the actual terminal measurement.
This uses no spectral-gap condition on the chosen duration. -/
theorem finite_time (ha : Tail.Agrees f ε) (hc : Tail.Controlled f M) (he : 0 ≤ ε)
    {y : Reg n} (hy : f y < 0) (hT : 0 < T) :
    Real.sqrt (success f T) ≤ (1 + T*M) * Real.exp (-(n:ℝ)*ε^2) := by
  refine le_trans (readout (targets f) _ (IndependentRegister.run n T T)) ?_
  rw [add_mul, one_mul, mul_assoc]
  refine add_le_add ?_ (deviation ha hc he hT)
  exact (Real.sqrt_le_sqrt (chance_mono (target_high ha hy) _)).trans
    (high_amplitude n hT he (right_mem_Icc.mpr hT.le))

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
