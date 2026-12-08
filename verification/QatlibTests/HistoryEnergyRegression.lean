module

import Qatlib.Concepts.QmaCompleteness.HistoryHam.RoundedEnergy
import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessVerifier

/-!
# Concrete consumers of exact and rounded history bounds

A single Pauli X gate accepts an initialized qubit with certainty. A single Hadamard
gate on the same initialized qubit accepts with probability one half, and dyadic
rounding at twelve bits retains a positive lower bound on the full history space.
-/

namespace QatlibTests.HistoryEnergyRegression

open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Matrix
open scoped BigOperators Classical

set_option autoImplicit false
set_option warningAsError true

/-- A circuit that flips the initialized qubit before measuring it. -/
private abbrev flipCircuit : QmaHistoryCircuit where
  qubits := 1
  gates := [.x 0]
  legal := by decide
  initZeroWires := {0}
  outputWire := 0

/-- A circuit that applies a Hadamard before measuring the initialized qubit. -/
private abbrev hadamardCircuit : QmaHistoryCircuit where
  qubits := 1
  gates := [.h 0]
  legal := by decide
  initZeroWires := {0}
  outputWire := 0

/-- The two computational basis labels of a single qubit. -/
private def bitState (b : Bool) : Reg 1 := fun _ => b

/-- A one-wire basis label is determined by its bit at wire zero. -/
private theorem bit_state_eq (y : Reg 1) : y = bitState (y 0) := by
  funext j
  rw [Fin.eq_zero j]
  rfl

/-- On one wire, the accepting mass is the squared norm of the true-bit amplitude. -/
private theorem accepting_mass (v : QState (Reg 1)) :
    (∑ y : Reg 1, if y 0 then ‖v y‖ ^ 2 else 0) = ‖v (bitState true)‖ ^ 2 := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun y : Reg 1 => y 0 = true) = {bitState true} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      simpa only [hy] using bit_state_eq y
    · rintro rfl
      rfl
  rw [h, Finset.sum_singleton]

/-- A normalized input on the one-qubit legal subspace has unit mass on the false bit. -/
private theorem legal_input_mass (v : QState (Reg 1)) (h : QmaInitLegal hadamardCircuit v)
    (hn : Normalized v) : v (bitState true) = 0 ∧ ‖v (bitState false)‖ ^ 2 = 1 := by
  have hz : v (bitState true) = 0 := by
    by_contra ht
    have he := h (bitState true) ht 0 (by simp [hadamardCircuit])
    change true = false at he
    contradiction
  refine ⟨hz, ?_⟩
  have hu : (Finset.univ : Finset (Reg 1)) = {bitState false, bitState true} := by
    ext y
    have hy := bit_state_eq y
    cases hh : y 0 <;> simp_all
  simpa [Normalized, hu, hz, show bitState false ≠ bitState true by decide] using hn

/-- The all-zero input is a legal, normalized witness for the flip circuit. -/
private theorem flip_witness : QmaInitLegal flipCircuit (Ket (bitState false)) ∧
    Normalized (Ket (bitState false)) := by
  refine ⟨?_, normalized_ket _⟩
  intro y hy j _
  have he : y = bitState false := by
    by_contra hn
    exact hy (by simp [Qatlib.Foundations.PureStateMath.Ket, hn])
  rw [he]
  rfl

/-- The one-gate flip sends the legal basis input to the accepting basis state. -/
private theorem flip_accepts :
    qmaHistoryAcceptProb flipCircuit (Ket (bitState false)) = 1 := by
  simp only [qmaHistoryAcceptProb_eq, bornProb_eq_normSq, finiteWordMatrix, Matrix.one_mul]
  rw [accepting_mass, cnotAux_fc_x_mulVec]
  change ‖PauliX true false * Ket (bitState false) (bitState false) +
    PauliX true true * Ket (bitState false) (bitState true)‖ ^ 2 = 1
  rw [show PauliX true false = 1 by rfl, show PauliX true true = 0 by rfl]
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-- All legal normalized inputs of the Hadamard circuit have acceptance probability one half. -/
private theorem hadamard_accepts (v : QState (Reg 1)) (h : QmaInitLegal hadamardCircuit v)
    (hn : Normalized v) : qmaHistoryAcceptProb hadamardCircuit v = 1 / 2 := by
  obtain ⟨hz, hm⟩ := legal_input_mass v h hn
  simp only [qmaHistoryAcceptProb_eq, bornProb_eq_normSq, finiteWordMatrix, Matrix.one_mul]
  rw [accepting_mass, cnotAux_fc_h_mulVec]
  change ‖Hadamard true false * v (bitState false) +
    Hadamard true true * v (bitState true)‖ ^ 2 = _
  rw [hz, mul_zero, add_zero, norm_mul, mul_pow, hm, mul_one]
  have hcoef : ‖Hadamard true false‖ = (Real.sqrt 2)⁻¹ := by
    change ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 1‖ = _
    rw [mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hcoef, inv_pow, Real.sq_sqrt (by norm_num), one_div]

example : ∃ η : QState (Fin 2 × Reg 1), Normalized η ∧
    qmaEnergy (qmaHistoryHamiltonian flipCircuit (qmaExactGates flipCircuit)) η = 0 := by
  have h := exact_history_energy flipCircuit _ flip_witness.1 flip_witness.2
  rw [flip_accepts, sub_self, zero_div] at h
  exact ⟨_, h⟩

example : ∃ η : QState (Fin 2 × Reg 1), Normalized η ∧
    qmaEnergy (qmaHistoryHamiltonian flipCircuit (qmaRoundedGates flipCircuit 12)) η ≤ 1 / 1024 := by
  have h := rounded_history_energy_upper flipCircuit 12 _ flip_witness.1 flip_witness.2
  rw [flip_accepts, sub_self, zero_div, zero_add] at h
  refine ⟨_, h.1, h.2.trans ?_⟩
  norm_num [gateRoundingBudget, flipCircuit, Reg, Fintype.card_fun]

example : ∀ η : QState (Fin 2 × Reg 1), Normalized η →
    1 / 512 ≤
      qmaEnergy (qmaHistoryHamiltonian hadamardCircuit (qmaRoundedGates hadamardCircuit 12)) η := by
  intro η hη
  have h := rounded_energy_lower hadamardCircuit 12 (1 / 2) (by norm_num) (by norm_num)
    (fun v hl hn => (hadamard_accepts v hl hn).le) η hη
  refine le_trans ?_ h
  norm_num [gateRoundingBudget, hadamardCircuit, Reg, Fintype.card_fun]

example : ∃ η : QState (Fin 2 × Reg 1), Normalized η :=
  ⟨Ket (0, bitState false), normalized_ket _⟩

example : ∃ v : QState (Reg 1), QmaInitLegal hadamardCircuit v ∧ Normalized v ∧
    qmaHistoryAcceptProb hadamardCircuit v = 1 / 2 :=
  ⟨Ket (bitState false), flip_witness.1, flip_witness.2,
    hadamard_accepts _ flip_witness.1 flip_witness.2⟩

example : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Reg 1)
    (qmaRoundedGates hadamardCircuit 12 0 - qmaExactGates hadamardCircuit 0)‖ ≤ 1 / 2048 := by
  refine (rounded_gate_operator_error hadamardCircuit 12 0).trans ?_
  norm_num [gateRoundingBudget, hadamardCircuit, Reg, Fintype.card_fun]

#print axioms exact_history_energy
#print axioms exact_energy_lower
#print axioms rounded_gate_operator_error
#print axioms energy_difference_le_gate_error
#print axioms rounded_history_energy_upper
#print axioms rounded_energy_lower

end QatlibTests.HistoryEnergyRegression
