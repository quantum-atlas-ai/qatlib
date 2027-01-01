/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Interior
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Population
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp finite comparison against distinct sampling

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker

namespace ClassicalPick

private theorem sharp (N k : ℕ) (h : 4*k ≤ N) (hk : 2 ≤ k) :
    ((k:ℝ)/N)^3 ≤ 7/16*(((k:ℝ)*(k-1:ℝ))/((N:ℝ)*((N:ℝ)-1))) := by
  have hl : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hN : 4*(k:ℝ) ≤ N := by exact_mod_cast h
  have hm : (8:ℝ) ≤ N := by linarith
  have hn : (0:ℝ) < N := by linarith
  have ho : (0:ℝ) < N-1 := by linarith
  have hc : 16*(k:ℝ)^2*(N-1:ℝ) ≤ 7*((k:ℝ)-1)*(N:ℝ)^2 := by
    by_cases ht : k = 2
    · rw [ht]
      push_cast
      linarith only [mul_nonneg (show 0 ≤ (N:ℝ)-8 by linarith)
        (show 0 ≤ 7*(N:ℝ)-8 by linarith)]
    have hx : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    calc
      _ ≤ 16*(k:ℝ)^2*N := by linarith only [sq_nonneg (k:ℝ)]
      _ ≤ 4*(k:ℝ)*(N:ℝ)^2 := by
        linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hn.le) (sub_nonneg.mpr hN)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  field_simp
  linarith only [hc]

/-- For a finite population at least three quarters marked, with at
least two misses available, the correct one-query minimax comparison
has a uniform factor of seven sixteenths. -/
theorem finite_factor {n : ℕ} (S : Finset (Reg n))
    (h : 4*Sᶜ.card ≤ Fintype.card (Reg n)) (hk : 2 ≤ Sᶜ.card) :
    1-Partial.clockSuccess S 1 ≤ 7/16*fresh Sᶜ := by
  have he : 1-Partial.fraction S = (Sᶜ.card:ℝ)/Fintype.card (Reg n) := by
    rw [Partial.fraction,card_compl,Nat.cast_sub (card_le_univ S),sub_div]
    rw [div_self (by positivity)]
  rw [Partial.clock_one,he,fresh_eq]
  exact sharp _ _ h hk

/-- The constant is attained at six marked labels among eight. -/
theorem attained :
    ∃ S : Finset (Reg 3), S.card = 6 ∧ 0 < fresh Sᶜ ∧
      1-Partial.clockSuccess S 1 = 7/16*fresh Sᶜ := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show 6 ≤ (univ : Finset (Reg 3)).card by rw [card_univ,card_reg];norm_num)
  refine ⟨S,hs,?_,?_⟩
  · norm_num [fresh_eq,card_compl,card_reg,hs]
  · rw [Partial.clock_one]
    norm_num [Partial.fraction,fresh_eq,card_compl,card_reg,hs]

/-- A strictly interior population with no single-miss degeneracy also
violates the quarter bound if one compares with distinct sampling. -/
theorem inside_quarter :
    ∃ S : Finset (Reg 4), S.card = 13 ∧ 0 < fresh Sᶜ ∧
      fresh Sᶜ/4 < 1-Partial.clockSuccess S 1 := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show 13 ≤ (univ : Finset (Reg 4)).card by rw [card_univ,card_reg];norm_num)
  refine ⟨S,hs,?_,?_⟩
  · norm_num [fresh_eq,card_compl,card_reg,hs]
  · rw [Partial.clock_one]
    norm_num [Partial.fraction,fresh_eq,card_compl,card_reg,hs]

end ClassicalPick

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
