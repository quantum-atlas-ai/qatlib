/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Copy and wire budgets for hidden-cut Fourier rounds

[StateHSP24], Algorithm 1, Fact 4.2, Section 4.4 and Appendix B.
The source action uses adjacent pairs of fresh copies. Each group bit
conditionally swaps that wire in every pair. The Fourier word surrounds
this action by group-register Hadamards. The budget counts fresh copies,
controlled swaps and the fan-out slots, for specified numbers of rounds
and copy pairs. Statistical choices of schedules use the stated promises.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.StateHSP24.CopyRounds

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

/-- The target registers contain one ordered pair of n-qubit copies per pair index. -/
abbrev PairRegister (n pairs : ℕ) := Fin pairs → Reg n × Reg n

/-- A controlled block swaps the selected wire in every pair, leaving the group register intact. -/
def swapAction {n pairs : ℕ} (z : Reg n × PairRegister n pairs) :
    Reg n × PairRegister n pairs :=
  (z.1, fun p =>
    (fun i => if z.1 i then (z.2 p).2 i else (z.2 p).1 i,
     fun i => if z.1 i then (z.2 p).1 i else (z.2 p).2 i))

/-- The exact controlled-SWAP action is a permutation with inverse itself. -/
theorem swap_action_involutive (n pairs : ℕ) :
    Function.Involutive (swapAction (n := n) (pairs := pairs)) := by
  intro z
  apply Prod.ext
  · rfl
  · funext p
    apply Prod.ext <;> funext i <;> by_cases h : z.1 i = true <;> simp [swapAction, h]

/-- The group-register Fourier gates and the conditional swapping permutation. -/
def samplingWord (n pairs : ℕ) : Circuit (Reg n × PairRegister n pairs) :=
  let H := TensorGate (HadamardN n) (1 : Matrix (PairRegister n pairs) (PairRegister n pairs) ℂ)
  [Step.gate H, Step.gate (permMatrix swapAction), Step.gate H]

/-- The finite register circuit acts unitarily before the group-register measurement. -/
theorem sampling_word_unitary (n pairs : ℕ) : IsUnitaryCircuit (samplingWord n pairs) := by
  have hH : TensorGate (HadamardN n)
      (1 : Matrix (PairRegister n pairs) (PairRegister n pairs) ℂ) ∈
        Matrix.unitaryGroup (Reg n × PairRegister n pairs) ℂ :=
    tensorGate_unitary (hadamardN_unitary n) (Matrix.unitaryGroup _ ℂ).one_mem
  simpa only [samplingWord, isUnitaryCircuit_gate, isUnitaryCircuit_nil, and_true] using
    (show _ ∧ _ ∧ _ from
      ⟨hH, permMatrix_unitary (swap_action_involutive n pairs), hH⟩)

/-- The supplied target state places an independent copy in each position of every pair. -/
def pairedInput {n pairs : ℕ} (ψ : QState (Reg n)) : QState (PairRegister n pairs) :=
  fun z => ∏ p : Fin pairs, ψ ((z p).1) * ψ ((z p).2)

/-- The sampling word is executed on the zero group register and the actual fresh pair tensor. -/
def samplingState {n pairs : ℕ} (ψ : QState (Reg n)) :
    QState (Reg n × PairRegister n pairs) :=
  Run 1 (samplingWord n pairs) (TensorState (Ket (ZeroStr n)) (pairedInput ψ))

/-- One preparation slot for each of the two copies of each pair. -/
abbrev CopySlot (pairs : ℕ) := Fin pairs × Bool

/-- Every round needs two actual target copy slots per pair. -/
theorem coherent_copy_count (pairs : ℕ) : Fintype.card (CopySlot pairs) = 2 * pairs := by
  simp [Nat.mul_comm]

/-- One controlled SWAP per wire of every pair in the source block. -/
def controlledSwaps (n pairs : ℕ) : List (Fin n × Fin pairs) :=
  (List.ofFn (fun i : Fin n => i)).flatMap fun i =>
    List.ofFn fun p : Fin pairs => (i, p)

/-- The conditional block uses n times the number of copy pairs in controlled SWAPs. -/
theorem controlled_swap_count (n pairs : ℕ) :
    (controlledSwaps n pairs).length = n * pairs := by
  simp [controlledSwaps, List.length_flatMap, List.map_ofFn, Function.comp_def,
    List.ofFn_const]

/-- A fan-out control slot for each wire and copy pair; the same slots are uncomputed and reused. -/
abbrev FanoutSlot (n pairs : ℕ) := Fin n × Fin pairs

/-- The fixed-size sampling plan charges all fresh targets and the reusable fan-out register. -/
theorem sampling_plan_budget (n rounds pairs : ℕ) :
    Fintype.card (Fin rounds × CopySlot pairs) = rounds * (2 * pairs) ∧
      Fintype.card (FanoutSlot n pairs) = n * pairs := by
  constructor
  · rw [Fintype.card_prod, Fintype.card_fin, coherent_copy_count]
  · simp

/-- With the Appendix B schedule, Fourier rounds and the final SWAP tests both hold two copies. -/
theorem haar_round_budget (n tests : ℕ) :
    Fintype.card (CopySlot 1) = 2 ∧
      Fintype.card ((Fin (n - 3) × CopySlot 1) ⊕ (Fin 6 × Fin tests × CopySlot 1)) ≤
        2 * n + 12 * tests := by
  refine ⟨coherent_copy_count 1, ?_⟩
  simp [CopySlot]
  omega

/-- For the fixed repetition count per candidate in Appendix B, the total copy count is linear
in the number of wires and every individual experiment uses two copies. This budget is conditional
on having at most the six candidates retained by the rank analysis. -/
theorem haar_linear_budget (n tests : ℕ) (hn : 0 < n) :
    Fintype.card ((Fin (n - 3) × CopySlot 1) ⊕ (Fin 6 × Fin tests × CopySlot 1)) ≤
      (2 + 12 * tests) * n ∧ Fintype.card (CopySlot 1) = 2 := by
  refine ⟨?_, (haar_round_budget n tests).1⟩
  calc
    _ ≤ 2 * n + 12 * tests := (haar_round_budget n tests).2
    _ ≤ 2 * n + (12 * tests) * n :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
    _ = (2 + 12 * tests) * n := by rw [Nat.add_mul]

/-- Pick an even copy count via the inverse-square pair budget in Fact 4.9. -/
def adaptivePairs (ε : ℝ) : ℕ :=
  ⌈(ε ^ 2)⁻¹⌉₊

/-- One copy batch has less than (2/epsilon^2+2) slots. Under the purity-derived
one-attempt novelty bound of Fact 4.9, this batch succeeds with probability at least one quarter. -/
theorem adaptive_attempt_budget (ε p : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hNovelty : (1 - (1 - ε ^ 2) ^ adaptivePairs ε) / 2 ≤ p) :
    (Fintype.card (CopySlot (adaptivePairs ε)) : ℝ) < 2 * (ε ^ 2)⁻¹ + 2 ∧
      1 / 4 ≤ p := by
  have hsq : 0 < ε ^ 2 := by positivity
  have hsq₁ : ε ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hε₁ hε.le]
  have hceil : (adaptivePairs ε : ℝ) < (ε ^ 2)⁻¹ + 1 :=
    Nat.ceil_lt_add_one (inv_nonneg.mpr hsq.le)
  have hcover : 1 ≤ (adaptivePairs ε : ℝ) * ε ^ 2 :=
    (inv_le_iff_one_le_mul₀ hsq).mp (Nat.le_ceil (ε ^ 2)⁻¹)
  constructor
  · rw [coherent_copy_count, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · have hdecay : (1 - ε ^ 2) ^ adaptivePairs ε ≤ 1 / 2 := by
      calc
        _ ≤ Real.exp (-(ε ^ 2)) ^ adaptivePairs ε :=
          pow_le_pow_left₀ (sub_nonneg.mpr hsq₁) (Real.one_sub_le_exp_neg (ε ^ 2)) _
        _ = Real.exp ((adaptivePairs ε : ℝ) * -(ε ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
    linarith

end Qatlib.Papers.StateHSP24.CopyRounds
