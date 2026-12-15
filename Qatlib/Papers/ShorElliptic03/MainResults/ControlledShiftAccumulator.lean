/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.Tactic

@[expose] public section

/-!
# The exact controlled group accumulator

Section 4.1 of [ProosZalka2003] replaces the group computation by controlled
additions of the classical powers of two of the two fixed points. The gate
word below uses exact permutations of a finite abelian group. It acts on
every superposition of the controls and accumulator and counts its controlled
group additions explicitly. The coordinate arithmetic and semiclassical
Fourier register reuse are outside this group-level model.

[Fixed source, pp. 10–11](https://arxiv.org/pdf/quant-ph/0301141v1#page=10).
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.ShorElliptic03.MainResults

/-- The two binary controls, before any semiclassical reuse. -/
abbrev ScalarControls (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

/-- A controlled addition of one supplied group element. -/
structure AccumulatorCommand (n : ℕ) (G : Type) where
  second : Bool
  bit : Fin n
  increment : G

variable {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The selected group addition is zero when the corresponding control is unset. -/
def activeIncrement (c : AccumulatorCommand n G) (b : ScalarControls n) : G :=
  if (if c.second then b.2 else b.1) c.bit then c.increment else 0

/-- Translation by the selected increment is a permutation with inverse subtraction. -/
def controlledGroupShift (c : AccumulatorCommand n G) :
    (ScalarControls n × G) ≃ (ScalarControls n × G) where
  toFun p := (p.1, p.2 + activeIncrement c p.1)
  invFun p := (p.1, p.2 - activeIncrement c p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem controlled_shift_unitary (c : AccumulatorCommand n G) :
    permMatrix (controlledGroupShift c) ∈ Matrix.unitaryGroup (ScalarControls n × G) ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply, apply_ite, star_one, star_zero]
  rw [Finset.sum_eq_single (controlledGroupShift c i)]
  · simp [Matrix.one_apply, (controlledGroupShift c).injective.eq_iff]
  · intro k _ hk
    simp [hk]
  · simp

private theorem apply_controlled_shift (c : AccumulatorCommand n G)
    (ψ : QState (ScalarControls n × G)) (b : ScalarControls n) (z : G) :
    ApplyGate (permMatrix (controlledGroupShift c)) ψ (b, z) = ψ (b, z - activeIncrement c b) := by
  classical
  let e := controlledGroupShift c
  change (permMatrix e).mulVec ψ (b, z) = ψ (e.symm (b, z))
  simp only [Matrix.mulVec, dotProduct, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm (b, z))]
  · simp
  · intro j _ hj
    have h : (b, z) ≠ e j := fun he => hj (by rw [he, e.symm_apply_apply])
    simp [h]
  · simp

/-- Each command contributes one controlled group permutation and no query. -/
def accumulatorWord (commands : List (AccumulatorCommand n G)) : Circuit (ScalarControls n × G) :=
  commands.map fun c => Step.gate (permMatrix (controlledGroupShift c))

/-- On arbitrary amplitudes, running the list subtracts the total active increment
when indexing the input amplitude. -/
theorem accumulator_word_apply (commands : List (AccumulatorCommand n G))
    (ψ : QState (ScalarControls n × G)) (b : ScalarControls n) (z : G) :
    Run 1 (accumulatorWord commands) ψ (b, z) =
      ψ (b, z - (commands.map fun c => activeIncrement c b).sum) := by
  induction commands generalizing ψ with
  | nil => simp [accumulatorWord]
  | cons c rest ih =>
    rw [accumulatorWord, List.map_cons, run_gate, show List.map _ rest = accumulatorWord rest from rfl,
      ih, apply_controlled_shift]
    simp [sub_sub, add_comm]

/-- The complete word has as many unitary macros as commands, with no black-box queries. -/
theorem accumulator_word_resources (commands : List (AccumulatorCommand n G)) :
    IsUnitaryCircuit (accumulatorWord commands) ∧
      GateCount (accumulatorWord commands) = commands.length ∧
      QueryCount (accumulatorWord commands) = 0 := by
  refine ⟨?_, ?_⟩
  · intro U h
    obtain ⟨c, _, heq⟩ := List.mem_map.mp h
    have he := Step.gate.inj heq
    rw [← he]
    exact controlled_shift_unitary c
  · induction commands with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ ih =>
      simp only [accumulatorWord, List.map_cons, GateCount, QueryCount, List.length_cons]
      exact ⟨congrArg (fun k : ℕ => k + 1) ih.1, ih.2⟩

/-- The source's two lists of powers-of-two controlled additions. -/
def binaryShiftSchedule (n : ℕ) (P Q : G) : List (AccumulatorCommand n G) :=
  (List.finRange n).map (fun i => ⟨false, i, (2 ^ i.val : ℕ) • P⟩) ++
    (List.finRange n).map (fun i => ⟨true, i, (2 ^ i.val : ℕ) • Q⟩)

/-- The scheduled group accumulator implements the two multiply-and-add sums on
every superposition with exactly twice the bit width in controlled shifts. -/
theorem binary_shift_accumulator (P Q : G)
    (ψ : QState (ScalarControls n × G)) (b : ScalarControls n) (z : G) :
    let word := accumulatorWord (binaryShiftSchedule n P Q)
    Run 1 word ψ (b, z) =
      ψ (b, z - ((∑ i : Fin n, if b.1 i then (2 ^ i.val : ℕ) • P else 0) +
        (∑ i : Fin n, if b.2 i then (2 ^ i.val : ℕ) • Q else 0))) ∧
    IsUnitaryCircuit word ∧ GateCount word = 2 * n ∧ QueryCount word = 0 := by
  have hledger := accumulator_word_resources (binaryShiftSchedule n P Q)
  dsimp only
  refine ⟨?_, hledger.1, ?_, hledger.2.2⟩
  · rw [accumulator_word_apply, binaryShiftSchedule, List.map_append, List.sum_append]
    simp [List.map_map, activeIncrement, ← Fin.sum_univ_def]
  · rw [hledger.2.1]
    simp [binaryShiftSchedule, two_mul]

end Qatlib.Papers.ShorElliptic03.MainResults
