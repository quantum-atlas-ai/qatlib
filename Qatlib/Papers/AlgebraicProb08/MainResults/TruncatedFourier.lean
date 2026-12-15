/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Fourier.QftPreparation.LocalQFTImplementation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Inverse-polynomial accuracy of the truncated dyadic Fourier circuit

[ChildsVanDam2010], §III.B, pp. 6–7, omits small controlled rotations from
the exact Fourier word. For any accuracy exponent the same truncated word has
inverse-polynomial operator error and log-linear gate count. The physical
swap gates used for output reversal are included in the count.
-/

public section
set_option autoImplicit false
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator Asymptotics

namespace Qatlib.Papers.AlgebraicProb08.MainResults

/-- Number of retained phase bands needed for error at most the inverse s-th power
of the wire count. The local Fourier filter admits phase exponents up to this value plus two. -/
@[expose] def phaseCutoff (s n : ℕ) : ℕ := (Nat.log 2 n + 1) * (s + 1) + 1

/-- The actual truncated dyadic circuit has a gate-count bound and an operator error
bound with the same cutoff, for every positive register width. -/
theorem truncated_qft_cost_error (s n : ℕ) (hn : 0 < n) :
    GateCount (localProgramCircuit (approxLocalQFT n (phaseCutoff s n))) ≤
      n * ((Nat.log 2 n + 1) * (s + 1) + 4) ∧
    ‖localProgramMatrix (approxLocalQFT n (phaseCutoff s n)) -
      localProgramMatrix (localQFT n)‖ ≤ 1 / (n : ℝ)^s := by
  let l := Nat.log 2 n + 1
  constructor
  · have h := (approxLocalQFT_actual_filter_and_cost n (phaseCutoff s n)).2.2.2.1
    refine h.trans ?_
    have half := Nat.div_le_self n 2
    dsimp only [phaseCutoff]
    nlinarith
  · refine (approxLocalQFT_operator_error_forward n (phaseCutoff s n)).trans ?_
    have hlog : (n : ℝ) ≤ (2 : ℝ)^l := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hp : (n : ℝ)^(s+1) ≤ ((2 : ℝ)^l)^(s+1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hlog _
    have den : 4 * (n : ℝ)^(s+1) ≤ (2 : ℝ)^(phaseCutoff s n + 1) := by
      change 4 * (n : ℝ)^(s+1) ≤ (2 : ℝ)^(l*(s+1)+2)
      rw [pow_add (2 : ℝ) (l*(s+1)) 2, pow_mul]
      nlinarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    calc
      Real.pi * (n : ℝ) * (n : ℝ)^s = Real.pi * (n : ℝ)^(s+1) := by rw [pow_succ]; ring
      _ ≤ 4 * (n : ℝ)^(s+1) := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity)
      _ ≤ _ := den

/-- With the accuracy exponent fixed, the physical gate count of the same circuit
is O(n log n), including its final register reversal. -/
theorem truncated_qft_gate_count_is_big_o (s : ℕ) :
    (fun n : ℕ => (GateCount (localProgramCircuit (approxLocalQFT n (phaseCutoff s n))) : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  apply Asymptotics.IsBigO.of_bound ((2 * (s : ℝ) + 6) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hbase : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa only [Nat.log2_eq_log_two, Real.logb] using Real.log2_le_logb n
  have hl : 1 ≤ Real.log n / Real.log 2 := (one_le_div h2).mpr hlog
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have cnt := (truncated_qft_cost_error s n (by omega)).1
  have cast : (GateCount (localProgramCircuit (approxLocalQFT n (phaseCutoff s n))) : ℝ) ≤
      (n : ℝ) * (((Nat.log 2 n : ℕ) + 1 : ℝ) * ((s : ℝ) + 1) + 4) := by exact_mod_cast cnt
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (h2.le.trans hlog))]
  refine cast.trans ?_
  calc
    _ ≤ (n : ℝ) * ((2 * (s : ℝ) + 6) * (Real.log n / Real.log 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      nlinarith [mul_nonneg (sub_nonneg.mpr hbase) (show (0 : ℝ) ≤ s+1 by positivity),
        mul_nonneg (sub_nonneg.mpr hl) (show (0 : ℝ) ≤ s+5 by positivity)]
    _ = _ := by ring

end Qatlib.Papers.AlgebraicProb08.MainResults
