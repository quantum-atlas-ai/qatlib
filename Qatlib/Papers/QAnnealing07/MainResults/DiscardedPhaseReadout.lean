/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.LocalUnitaryDiscard
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discarded phase clocks in quantum simulated annealing

At the end of Section IV, [SommaBoixoBarnum2007] observes that the inverse Fourier transform
can be omitted when the phase ancillas are discarded. This module proves the reduced-state
identity for arbitrary input density matrices and for a schedule of controlled walk powers.
It counts repetitions of supplied controlled walks when the binary powers are expanded.
Synthesis of the walk from a Markov chain and the final ground-state error are separate
properties of the annealing algorithm.

[Fixed source, p. 4](https://arxiv.org/pdf/0712.1008v1#page=4).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FiniteLocc.LOCCProgram

namespace Qatlib.Papers.QAnnealing07.MainResults

variable {D M : ℕ}

/-- The controlled walk power uses the clock as the second register. -/
def walkClockPowers (W : Matrix (Fin D) (Fin D) ℂ) (M : ℕ) :
    Matrix (Fin D × Fin M) (Fin D × Fin M) ℂ :=
  fun x y => if x.2 = y.2 then (W ^ (x.2.val : ℕ)) x.1 y.1 else 0

/-- The equal superposition on `M` phase labels as a clock density matrix. -/
def uniformPhaseClock (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  fun _ _ => (M : ℂ)⁻¹

/-- Attaching a clock and applying the controlled powers gives the joint matrix at the end
of the phase-entangling part of the routine. -/
def walkClockJoint (W ρ : Matrix (Fin D) (Fin D) ℂ) (σ : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin D × Fin M) (Fin D × Fin M) ℂ :=
  walkClockPowers W M * TensorGate ρ σ * (walkClockPowers W M)ᴴ

/-- The clock entry controls the corresponding two-sided walk power in the joint matrix. -/
theorem walk_clock_joint_entry (W ρ : Matrix (Fin D) (Fin D) ℂ)
    (σ : Matrix (Fin M) (Fin M) ℂ) (i j : Fin D) (a b : Fin M) :
    walkClockJoint W ρ σ (i, a) (j, b) = σ a b * ((W ^ a.val) * ρ * (W ^ b.val)ᴴ) i j := by
  have hleft (k : Fin D) (l : Fin M) :
      (walkClockPowers W M * TensorGate ρ σ) (i, a) (k, l) =
        σ a l * ((W ^ a.val) * ρ) i k := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, walkClockPowers, tensorGate_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hright (k : Fin D) (l : Fin M) :
      (walkClockPowers W M)ᴴ (k, l) (j, b) =
        if b = l then (W ^ b.val)ᴴ k j else 0 := by
    by_cases h : b = l <;> simp [Matrix.conjTranspose_apply, walkClockPowers, h]
  unfold walkClockJoint
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hleft, hright, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsum : σ a b * ((W ^ a.val) * ρ * (W ^ b.val)ᴴ) i j =
      ∑ k, σ a b * (((W ^ a.val) * ρ) i k * (W ^ b.val)ᴴ k j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- Discarding an equal-superposition clock gives a uniform average over conjugation by each
walk power. -/
def walkPowerAverage (M : ℕ) (W ρ : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (M : ℂ)⁻¹ • ∑ a : Fin M, (W ^ a.val) * ρ * (W ^ a.val)ᴴ

/-- One phase-estimation stage performed through the clock readout unitary, with its clock
discarded. -/
def discardAfterPhaseReadout (V : Matrix (Fin M) (Fin M) ℂ)
    (W ρ : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  let joint := walkClockJoint W ρ (uniformPhaseClock M)
  let readout := TensorGate (1 : Matrix (Fin D) (Fin D) ℂ) V
  PartialTrace (readout * joint * readoutᴴ)

/-- Omitting any unitary on the discarded clock, in particular the inverse Fourier transform,
preserves the system operator. The resulting channel is the exact finite walk-power average. -/
theorem discard_phase_readout_eq_average (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin M) ℂ) (W ρ : Matrix (Fin D) (Fin D) ℂ) :
    discardAfterPhaseReadout V W ρ =
      PartialTrace (walkClockJoint W ρ (uniformPhaseClock M)) ∧
    PartialTrace (walkClockJoint W ρ (uniformPhaseClock M)) = walkPowerAverage M W ρ := by
  constructor
  · exact partialTrace_conj_tensorRight _ V hV
  · ext i j
    simp only [PartialTrace, walk_clock_joint_entry, uniformPhaseClock, walkPowerAverage,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]

/-- The elementary controlled-walk multiplicities for the binary powers of a `p`-bit clock. -/
def binaryWalkMultiplicities (p : ℕ) : List ℕ := (List.range p).map (fun j => 2 ^ j)

/-- Expanding the binary powers calls the supplied controlled walk exactly `2^p - 1` times. -/
theorem binary_walk_multiplicities_total (p : ℕ) :
    (binaryWalkMultiplicities p).sum = 2 ^ p - 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hp : 0 < 2 ^ p := Nat.pow_pos (by decide)
    have hs : binaryWalkMultiplicities (p + 1) = binaryWalkMultiplicities p ++ [2 ^ p] := by
      simp [binaryWalkMultiplicities, List.range_succ]
    rw [hs, List.sum_append, List.sum_singleton, ih, pow_succ]
    omega

/-- In clock branch `a`, the enabled binary applications of controlled walk sum to exactly
`a.val`. All higher bits are zero because the clock width is `p`. -/
theorem enabled_binary_walks_eq_value (p : ℕ) (a : Fin (2 ^ p)) :
    (∑ j ∈ (Finset.range p).filter (fun j => a.val.testBit j), 2 ^ j) = a.val := by
  have h : (Finset.range p).filter (fun j => a.val.testBit j) = a.val.bitIndices.toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
    by_contra! hj
    have hlt : a.val < 2 ^ j := a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hj)
    exact (not_le_of_gt hlt) (Nat.ge_two_pow_of_testBit hb)
  rw [h, List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

/-- The diagonal clock block uses the power accumulated by the enabled controlled-walk calls. -/
theorem walk_clock_block_eq_binary_power (p : ℕ) (W : Matrix (Fin D) (Fin D) ℂ)
    (i j : Fin D) (a : Fin (2 ^ p)) :
    walkClockPowers W (2 ^ p) (i, a) (j, a) =
      (W ^ (∑ b ∈ (Finset.range p).filter (fun b => a.val.testBit b), 2 ^ b)) i j := by
  rw [enabled_binary_walks_eq_value]
  simp [walkClockPowers]

/-- Execute the phase-readout and discard step for every walk in temporal order. -/
def discardedPhaseSchedule (V : Matrix (Fin M) (Fin M) ℂ)
    (walks : List (Matrix (Fin D) (Fin D) ℂ)) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  walks.foldl (fun input W => discardAfterPhaseReadout V W input) ρ

/-- The schedule with phase readouts gives the same system operator as iterating the power
averages. It uses `Q(2^p - 1)` controlled-walk calls for `Q` walks at clock width `p`. -/
theorem discarded_phase_schedule_guarantee (p : ℕ)
    (V : Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ p)) ℂ)
    (walks : List (Matrix (Fin D) (Fin D) ℂ)) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    discardedPhaseSchedule V walks ρ = walks.foldl (fun input W => walkPowerAverage (2 ^ p) W input) ρ ∧
    (walks.flatMap (fun _ => binaryWalkMultiplicities p)).sum = walks.length * (2 ^ p - 1) := by
  induction walks generalizing ρ with
  | nil => simp [discardedPhaseSchedule]
  | cons W ws ih =>
    have h := discard_phase_readout_eq_average V hV W ρ
    constructor
    · change discardedPhaseSchedule V ws (discardAfterPhaseReadout V W ρ) = _
      rw [h.1.trans h.2, (ih _).1]
      rfl
    · simp [binary_walk_multiplicities_total, (ih ρ).2, Nat.add_mul, Nat.add_comm]

end Qatlib.Papers.QAnnealing07.MainResults
