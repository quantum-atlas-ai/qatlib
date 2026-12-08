/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.CoherentOrientation
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.ExactQueryLower
public import Qatlib.Papers.AdversarySrch07.MainResults.SourceAsymptotics
public import Mathlib.Order.Lattice.Nat

/-!
# Exact-query cost of ordinary ordered search

[ChildsLee2008], §§1–3, uses the zero-error query cost to identify a marked
position from comparison bits. The domain of the infimum below contains the
actual finite-workspace circuits, their normalized initial states, and their
exact computational-basis readouts. An absent implementation has infinite cost.
-/

public section

set_option autoImplicit false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped ENNReal

namespace Qatlib.Papers.AdversarySrch07.MainResults

/-- A finite basis for the auxiliary work register with its actual index instances. -/
structure ThresholdWorkspace where
  /-- Basis of the auxiliary workspace. -/
  carrier : Type
  /-- Enumeration of the basis. -/
  enumeration : Fintype carrier
  /-- Equality test on the basis. -/
  equality : DecidableEq carrier

attribute [instance] ThresholdWorkspace.enumeration ThresholdWorkspace.equality

/-- An exact ordinary threshold algorithm, allowing any finite workspace and any basis
decoder whose correct-output event has full Born probability on each input. -/
structure ExactThresholdAlgorithm (n : ℕ) where
  /-- The finite basis chosen for this algorithm. -/
  work : ThresholdWorkspace
  /-- Word with a native answer-bit query at each query instruction. -/
  word : Circuit ((Fin n × work.carrier) × Bool)
  /-- Each known gate is unitary. -/
  legal : IsUnitaryCircuit word
  /-- The input-independent initial pure state. -/
  initial : QState ((Fin n × work.carrier) × Bool)
  /-- The initial state has unit Euclidean norm. -/
  normalized : Normalized initial
  /-- A failed readout can be represented together with all genuine positions. -/
  readout : ((Fin n × work.carrier) × Bool) → Option (Fin n)
  /-- Full Born success for each possible threshold. -/
  success : ∀ w : Fin n, MeasureProb
    (Run (BitOracleOn (fun p : Fin n × work.carrier => thresholdBit w p.1)) word initial)
    (Finset.univ.filter (fun v => readout v = some w)) = 1

/-- Infimum of the actual query counts of exact threshold algorithms. -/
noncomputable def thresholdExactQueries (n : ℕ) : ℝ≥0∞ :=
  ⨅ A : ExactThresholdAlgorithm n, (QueryCount A.word : ℝ≥0∞)

/-- Whenever an exact threshold algorithm exists, one attains the infimum with its
natural-number query count. -/
theorem threshold_query_minimum {n : ℕ} (h : Nonempty (ExactThresholdAlgorithm n)) :
    ∃ A : ExactThresholdAlgorithm n, thresholdExactQueries n = (QueryCount A.word : ℝ≥0∞) ∧
      ∀ B : ExactThresholdAlgorithm n, QueryCount A.word ≤ QueryCount B.word := by
  classical
  let costs := Set.range (fun A : ExactThresholdAlgorithm n => QueryCount A.word)
  have hcost : costs.Nonempty := h.elim fun A => ⟨_, A, rfl⟩
  obtain ⟨A, hA⟩ := Nat.sInf_mem hcost
  change QueryCount A.word = sInf costs at hA
  have hleast (B : ExactThresholdAlgorithm n) : QueryCount A.word ≤ QueryCount B.word := by
    rw [hA]
    exact Nat.sInf_le (s := costs) ⟨B, rfl⟩
  refine ⟨A, le_antisymm (iInf_le _ A) (le_iInf fun B => ?_), hleast⟩
  exact_mod_cast hleast B

open Qatlib.Papers.AdversarySrch07.MainResults (ospAdvNonneg ospAdvNeg)
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open scoped Asymptotics

/-- The exact native circular adversary bound yields an ordinary-comparison lower
envelope after charging the single query used to obtain the orientation. -/
noncomputable def thresholdLowerEnvelope (n : ℕ) : ℝ := (ospAdvNonneg n).toReal / 2 - 1

/-- Every exact ordinary algorithm pays at least the lower envelope. The circular
algorithm used here is one coherent word with an input-independent initial state. -/
theorem ordinary_word_query_lower {n : ℕ} (hn : 0 < n) (A : ExactThresholdAlgorithm n) :
    thresholdLowerEnvelope n ≤ (QueryCount A.word : ℝ) := by
  obtain ⟨hl, hs, hq, hout⟩ :=
    simulate_threshold_identification_coherently hn A.word A.legal A.initial A.normalized A.readout
  have h := osp_adv_neg_le_twice_native_query_count hn _ _ _ hl hs
    (fun x => (hout x).trans (A.success _))
  rw [hq] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  push_cast at hr
  have gain := (osp_signed_gain_bounds hn).2.2.1
  unfold thresholdLowerEnvelope
  linarith

/-- The same lower bound applies to the infimum over all finite-workspace exact
ordinary comparison algorithms, with the actual number of query instructions as cost. -/
theorem ordinary_exact_query_lower {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (thresholdLowerEnvelope n) ≤ thresholdExactQueries n := by
  unfold thresholdExactQueries
  apply le_iInf
  intro A
  simpa using ENNReal.ofReal_le_ofReal (ordinary_word_query_lower hn A)

/-- After subtracting the ordinary leading term, the real lower envelope has a
bounded remainder. The estimate follows from the finite error bound in Corollary 5. -/
theorem threshold_lower_remainder_is_big_o :
    (fun n : ℕ => thresholdLowerEnvelope n - Real.log n / Real.pi) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  let c := (Real.eulerMascheroniConstant + Real.log 8) / Real.pi - 1
  apply Asymptotics.IsBigO.of_bound (9 / Real.pi + |c|)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  let residual := (ospAdvNonneg n).toReal - (2 / Real.pi) *
    (Real.log n + Real.eulerMascheroniConstant + Real.log 8)
  have heq : thresholdLowerEnvelope n - Real.log n / Real.pi = residual / 2 + c := by
    dsimp [thresholdLowerEnvelope, residual, c]
    ring
  have herr : |residual| ≤ 9 / Real.pi * (n : ℝ)⁻¹ := osp_adv_log_error hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by exact_mod_cast (show 0 < n by omega))]
    exact_mod_cast (show 1 ≤ n by omega)
  have hsmall := herr.trans (mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 9 / Real.pi))
  rw [heq, Real.norm_eq_abs, norm_one, mul_one]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_one] at hsmall
  linarith [abs_nonneg residual]

end Qatlib.Papers.AdversarySrch07.MainResults
