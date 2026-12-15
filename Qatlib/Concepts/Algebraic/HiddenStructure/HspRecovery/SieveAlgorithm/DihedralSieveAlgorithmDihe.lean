/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.SieveAlgorithm.DihedralSieveBridge
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.SieveAlgorithm.DihedralSieveAlgorithmStat

@[expose] public section

/-!
# Correctness and success bound for the dihedral sieve

This module proves `DihedralSieveAlgorithm`, the explicit parity-output and resource
specification associated with Algorithm 1 of [Kuperberg2005]. It identifies the ideal run's
probability of returning the correct parity with the probability that the final list contains
the distinguished label.

## Main statements

* `clause5_readout_hit`: successful readout is the indicator of distinguished-label membership.
* `clause5_run_success_eq_hit`: the run's success probability is the corresponding hitting
  probability.
* `dihedralSieveAlgorithm`: no incorrect Boolean outputs, the stated success lower bound, and
  the exact attached resource triple.

## References

* [Kuperberg, Algorithm 1 and Theorem 3.1][Kuperberg2005]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.HspRecovery.RecordExtract

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Qatlib.Concepts.HspRecovery.SieveAlgorithm

open Qatlib

/-- The ideal readout's probability of returning the correct parity is one if the distinguished
label is in the list and zero otherwise. -/
private theorem clause5_readout_hit (n : ℕ) (s : ZMod (2 ^ n)) (L : List (ZMod (2 ^ n))) :
    idealReadout n s L (some (decide (s.val % 2 = 1)))
      = if ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L then 1 else 0 := by
  classical
  rw [idealReadout]
  cases hF : L.find? (fun r => decide (r = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)))) with
  | none =>
      have hnm : ¬((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L := by
        intro hmem
        exact absurd (List.find?_eq_none (p := fun r =>
          decide (r = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)))).1 hF _ hmem) (by simp)
      show (PMF.pure (none : Option Bool)) (some (decide (s.val % 2 = 1)))
          = if ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L then 1 else 0
      rw [PMF.pure_apply, ite_eq_right (by simp), ite_eq_right hnm]
  | some r =>
      have hr : r = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) :=
        of_decide_eq_true (List.find?_some (p := fun x =>
          decide (x = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)))) hF)
      have hmem : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L := by
        have hrm := List.mem_of_find?_eq_some hF
        rwa [hr] at hrm
      show (parityReadout (dihedralQubitState (2 ^ n) s r)
          (normalized_dihedralQubitState (2 ^ n) s r)).map some
          (some (decide (s.val % 2 = 1)))
          = if ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L then 1 else 0
      rw [hr, dihedralParityReadoutPure, PMF.pure_map, PMF.pure_apply, ite_eq_left hmem]
      simp

/-- The ideal run's correct-parity probability equals the total probability mass of final label
lists containing the distinguished label. -/
private theorem clause5_run_success_eq_hit (n m : ℕ) (s : ZMod (2 ^ n)) :
    (dihedralSieveRun n m s).1 (some (decide (s.val % 2 = 1)))
      = ∑' L : List (ZMod (2 ^ n)),
        if ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L
          then ((idealFreshRecords n (24 * 2 ^ (3 * m))).bind (idealSieveRec n m m)) L
          else 0 := by
  show (((idealFreshRecords n (24 * 2 ^ (3 * m))).bind (idealSieveRec n m m)).bind
      (idealReadout n s)) (some (decide (s.val % 2 = 1))) = _
  rw [PMF.bind_apply]
  refine tsum_congr fun L => ?_
  rw [clause5_readout_hit n s L]
  by_cases hL : ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) ∈ L
  · rw [ite_eq_left hL, ite_eq_left hL, mul_one]
  · rw [ite_eq_right hL, ite_eq_right hL, mul_zero]

/-- The `DihedralSieveAlgorithm` specification holds: with the prescribed square-root window
parameter, incorrect parity outputs have zero probability, correct parity satisfies the
explicit lower bound, and the attached resource triple has the stated value. This supplies
the finite-parameter guarantee for [Kuperberg, Algorithm 1][Kuperberg2005]. -/
theorem dihedralSieveAlgorithm : DihedralSieveAlgorithm := by
  intro n hn S _ _ _ f s hf
  refine ⟨fun b hb =>
      dihedralSieveWrongAnswerZero n (Nat.ceil (Real.sqrt (n - 1))) s b hb,
    ?_, dihedralSieveBudget n (Nat.ceil (Real.sqrt (n - 1))) s⟩
  rw [clause5_run_success_eq_hit n (Nat.ceil (Real.sqrt (n - 1))) s]
  refine le_trans ?_
    (dihedralSieveIdealHit n (Nat.ceil (Real.sqrt (n - 1))) hn rfl)
  exact ENNReal.ofReal_le_ofReal
    (sub_le_self _ (Real.rpow_pos_of_pos (by norm_num) _).le)

end Qatlib.Concepts.HspRecovery.SieveAlgorithm
