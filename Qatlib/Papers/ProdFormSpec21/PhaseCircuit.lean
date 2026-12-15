/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

/-!
# Product formula and phase estimation circuits

[ProdFormSpec21], Section II and the quantum phase estimation application.
Each Hermitian layer gives a parameterized unitary. The layer list is in
matrix product order, so the rightmost evolution is executed first.
The phase register uses the Fourier basis on (2^ell) labels, and the
controlled-power block queries the repeated product formula. The exact
grid theorem concerns circuit readout on an eigenstate of this unitary.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.PhaseCircuit

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One first-order product formula step in the layer order of the source. -/
def productStep (dt : ℝ) (layers : List (Matrix I I ℂ)) : Matrix I I ℂ :=
  (layers.map fun H => HamiltonianEvolution H dt).prod

/-- Execute the layer product from its rightmost factor to its leftmost factor. -/
def layerWord (dt : ℝ) : List (Matrix I I ℂ) → Circuit I
  | [] => []
  | H :: rest => layerWord dt rest ++ [Step.gate (HamiltonianEvolution H dt)]

/-- The chronological word implements exactly one product formula step. -/
theorem run_layer_word (dt : ℝ) (layers : List (Matrix I I ℂ)) (ψ : QState I) :
    Run 1 (layerWord dt layers) ψ = ApplyGate (productStep dt layers) ψ := by
  induction layers with
  | nil => simp [layerWord, productStep, applyGate_one]
  | cons H rest ih =>
    simp [layerWord, productStep, run_append, ih, applyGate_mul]

/-- The repeated chronological word realizes the corresponding matrix power. -/
theorem run_product_formula (dt : ℝ) (layers : List (Matrix I I ℂ))
    (steps : ℕ) (ψ : QState I) :
    Run 1 (RepeatCircuit (layerWord dt layers) steps) ψ =
      ApplyGate (productStep dt layers ^ steps) ψ := by
  induction steps generalizing ψ with
  | zero => simp [RepeatCircuit, applyGate_one]
  | succ steps ih =>
    simp [RepeatCircuit, run_append, ih, run_layer_word, pow_succ, applyGate_mul]

/-- Every executed layer is unitary when its generator is Hermitian. -/
theorem product_step_unitary (dt : ℝ) (layers : List (Matrix I I ℂ))
    (h : ∀ H ∈ layers, H.IsHermitian) :
    productStep dt layers ∈ Matrix.unitaryGroup I ℂ := by
  induction layers with
  | nil => exact (Matrix.unitaryGroup I ℂ).one_mem
  | cons H rest ih =>
    exact (Matrix.unitaryGroup I ℂ).mul_mem
      (hamiltonianEvolution_unitary (h H List.mem_cons_self) dt)
      (ih fun H hH => h H (List.mem_cons_of_mem _ hH))

/-- Prepare the phase register, apply the controlled powers, and perform inverse Fourier readout. -/
def phaseWord (bits : ℕ) (U : Matrix I I ℂ) : Circuit (Fin (2 ^ bits) × I) :=
  let M := 2 ^ bits
  [Step.gate (TensorGate (QFTMatrix M) (1 : Matrix I I ℂ)),
    Step.gate (ControlledPowers U M), Step.gate (TensorGate (QFTMatrix M)ᴴ 1)]

/-- The phase-estimation circuit for a repeated product formula exactly identifies a grid phase. -/
theorem product_formula_grid_readout (dt : ℝ) (layers : List (Matrix I I ℂ))
    (steps bits : ℕ) {ψ : QState I} (hψ : Normalized ψ) (j : Fin (2 ^ bits))
    (heigen : (productStep dt layers ^ steps) *ᵥ ψ =
      (primRoot (2 ^ bits) ^ ((j.val : ℤ))) • ψ) :
    MeasureProb
      (Run 1 (phaseWord bits (productStep dt layers ^ steps))
        (TensorState (Ket (⟨0, by positivity⟩ : Fin (2 ^ bits))) ψ))
      ({j} ×ˢ (Finset.univ : Finset I)) = 1 := by
  have hM : 0 < 2 ^ bits := by positivity
  simp only [phaseWord, run_gate, run_nil, applyGate_tensorGate, applyGate_one,
    qftMatrix_ket_zero]
  simpa only [ApplyGate] using
    (qpe_exact_readout hM hψ j heigen).2

end Qatlib.Papers.ProdFormSpec21.PhaseCircuit
