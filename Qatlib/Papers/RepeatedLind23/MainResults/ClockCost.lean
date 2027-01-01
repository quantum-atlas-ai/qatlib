/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ProductChecks
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalSingle

@[expose] public section

/-!
# A free qubit split among arbitrarily many bath labels

The same Hamiltonian is shared by the labels. There are no jump
operators or bath fields. Its actual collision error can be made small
within a budget linear in the number of labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {m : ℕ}

theorem clock_family (m : ℕ) :
    Matches clock (fun _ : Fin m => 0) (fun _ => 1/2) := by
  intro X
  change lindbladApply clock X = _
  have h : noise (0 : Operator 2) (1 / 2) X = 0 := by
    simp [noise,interaction,RIBudgets.commutator,Matrix.traceRight]
    ext i j
    simp
  simp only [h, Finset.sum_const_zero, add_zero]
  simp [clock, lindbladApply, drift, RIBudgets.commutator]

private theorem free_terms (hm : 0 < m) :
    maxRate hm clock.ham (fun _ => 0) = 2 / m ∧
    bend m clock.ham + maxTail hm clock.ham (fun _ => 0) (fun _ => 0) ≤ 128 := by
  have hi : interaction (0 : Operator 2) = 0 := by
    ext i j
    simp [interaction]
  have he : energy 0 = 0 := by simp [energy]
  have hz : ‖clock.ham‖ = 1 := CStarRing.norm_of_mem_unitary pauliZ_unitary
  have hu : 1 / (m : ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hm)
  have hg : strength (share m clock.ham) 0 0 ≤ 1 := by
    simpa [strength, gamma, share_norm, hi, he, hz] using hu
  have h : maxTail hm clock.ham (fun _ => 0) (fun _ => 0) ≤ 126 := by
    unfold maxTail peak
    apply Finset.sup'_le
    intro i _
    refine (physical_tail (share m clock.ham) 0 0).trans ?_
    have hn : 0 ≤ strength (share m clock.ham) 0 0 :=
      (norm_nonneg _).trans (le_max_left _ _)
    linarith only [pow_le_one₀ hn hg (n := 3),pow_le_one₀ hn hg (n := 4)]
  constructor
  · simp [maxRate, peak, rate, hi, share_norm, hz, div_eq_mul_inv]
    exact Finset.sup'_const (s := Finset.univ) ⟨⟨0,hm⟩,Finset.mem_univ _⟩ _
  · rw [bend,hz]
    linarith only [h,pow_le_one₀ (by positivity) hu (n := 2)]

theorem clock_cost (hm : 0 < m) :
    cost hm clock (fun _ => 0) (fun _ => 0) ≤ 260 * m := by
  let B := bend m clock.ham + maxTail hm clock.ham (fun _ => 0) (fun _ => 0)
  obtain ⟨ha,hb⟩ := free_terms hm
  have hc : lindbladOneNorm clock ≤ 2 := by
    have hz : ‖pauliZ‖ = 1 := CStarRing.norm_of_mem_unitary pauliZ_unitary
    exact (generator_norm_le clock).trans (by simp [clock, hz])
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hu : 2 / (m : ℝ) + B ≤ 130 := by
    unfold B
    linarith only [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hm',hb]
  unfold cost coefficient passCost
  rw [ha, show (m : ℝ) * (m - 1) / 2 * (2 / m) = m - 1 by field_simp]
  linarith only [hm', pow_le_pow_left₀ (generator_nonneg clock) hc 2,
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm')]

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
