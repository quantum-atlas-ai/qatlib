/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A one-point comparison for the terminal success amplitude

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

open IndependentRegister

/-- The all-ones label is the unique minimizing outcome of the defect cost. -/
theorem unique_target (n : ℕ) :
    targets (perturbedPot (n := n)) = {allOnes n} := by
  ext x
  constructor
  · intro hx
    have ht := (Finset.mem_filter.mp hx).2 (allOnes n)
    apply Finset.mem_singleton.mpr
    by_contra h
    rw [perturbedPot_of_ne h, perturbedPot_allOnes] at ht
    exact (show (0:ℝ) ≤ weightPot x from Nat.cast_nonneg _).not_gt (by linarith)
  · intro hx
    obtain rfl := Finset.mem_singleton.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
    by_cases h : y = allOnes n
    · rw [h]
    rw [perturbedPot_allOnes, perturbedPot_of_ne h]
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (Nat.cast_nonneg _)

/-- The measured success amplitude is one coordinate of the full evolved state. -/
theorem corner_readout (n : ℕ) (T : ℝ) :
    Real.sqrt (success (perturbedPot (n := n)) T) =
      ‖driven perturbedPot T T (allOnes n)‖ := by
  simp [success, unique_target, chance, BornProb, Real.sqrt_sq]

/-- The far-corner coupling is small at all times, even at short durations. -/
theorem corner_error (n : ℕ) (hT : 0 < T) :
    Real.sqrt (nrmSq (driven perturbedPot T T - run n T T)) ≤
      T * ((n+1:ℝ)*(1/Real.sqrt 2)^n) := by
  apply displacement _ hT (by positivity)
  intro t ht
  have hs : t/T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1.le hT.le, (div_le_one hT).mpr ht.2.le⟩
  rw [corner_action hs]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) hs.2)
    (trajectory_corner n hT (Ioo_subset_Icc_self ht)) (norm_nonneg _) (by positivity)

/-- A direct terminal probability estimate independent of the gap criterion. -/
theorem corner_time (n : ℕ) (hT : 0 < T) :
    Real.sqrt (success (perturbedPot (n := n)) T) ≤
      (1+T*(n+1:ℝ))*(1/Real.sqrt 2)^n := by
  rw [corner_readout, add_mul, one_mul, mul_assoc T]
  exact (pointwise _ _ (run n T T)).trans (add_le_add
    (trajectory_corner n hT (right_mem_Icc.mpr hT.le)) (corner_error n hT))

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
