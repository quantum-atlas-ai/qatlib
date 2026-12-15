/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.Tactic.Ring

/-!
# Parallel and sequential probe circuits

[QuantumMetro05], Figures 1 and 2 and Equation (5). The two computational
states label the extremal eigenvectors of the probe generator. The parallel
word applies the phase in that eigenbasis and measures each probe in the
X basis. The sequential word alternates calls on one probe with the supplied
control operations on the probe and auxiliary registers.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QuantumMetro05.ProbeCircuits

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

/-- The phase imparted by the probe generator in its two-level eigenbasis. -/
def probePhase (low high φ : ℝ) (b : Bool) : ℂ :=
  Complex.exp (-(Complex.I * (φ : ℂ)) * (if b then (high : ℂ) else low))

/-- The tensor product of all probe queries, evaluated on a common register basis string. -/
def parallelQuery (n : ℕ) (low high φ : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun z => ∏ j : Fin n, probePhase low high φ (z j)

/-- The unentangled input is the tensor product of the equally weighted extremal states. -/
def separableInput (n : ℕ) : QState (Reg n) :=
  Uniform (Reg n)

/-- Equation (5)'s equally weighted superposition on a nonempty probe register. -/
def entangledInput (n : ℕ) : QState (Reg (n + 1)) :=
  (Real.sqrt 2 : ℂ)⁻¹ •
    (Ket (ZeroStr (n + 1)) + Ket (fun _ : Fin (n + 1) => true))

/-- Each probe is addressed by its own X-basis readout, via a tensor Hadamard layer. -/
def parallelWord (n : ℕ) (low high φ : ℝ) : Circuit (Reg n) :=
  [Step.gate (parallelQuery n low high φ), Step.gate (HadamardN n)]

/-- Turning the parallel phase gate on a basis input multiplies it by the product phase. -/
theorem parallel_query_ket (n : ℕ) (low high φ : ℝ) (z : Reg n) :
    ApplyGate (parallelQuery n low high φ) (Ket z) =
      (∏ j : Fin n, probePhase low high φ (z j)) • Ket z := by
  funext y
  rw [parallelQuery, applyGate_diagonal]
  by_cases h : y = z
  · subst y
    simp [Ket, Pi.smul_apply, smul_eq_mul]
  · simp [Ket, h, Pi.smul_apply, smul_eq_mul]

/-- A matrix gate distributes over the addition of two amplitude vectors. -/
private theorem apply_gate_add {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ χ : QState I) :
    ApplyGate U (ψ + χ) = ApplyGate U ψ + ApplyGate U χ := by
  simp only [ApplyGate, Matrix.mulVec_add]

/-- A matrix gate commutes with scalar multiplication of amplitudes. -/
private theorem apply_gate_smul {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (c : ℂ) (ψ : QState I) :
    ApplyGate U (c • ψ) = c • ApplyGate U ψ := by
  simp only [ApplyGate, Matrix.mulVec_smul]

/-- The actual X-basis readout retains the two extremal phases of the entangled input. -/
theorem entangled_readout (n : ℕ) (low high φ : ℝ) :
    Run 1 (parallelWord (n + 1) low high φ) (entangledInput n) =
      (Real.sqrt 2 : ℂ)⁻¹ •
        (probePhase low high φ false ^ (n + 1) •
          ApplyGate (HadamardN (n + 1)) (Ket (ZeroStr (n + 1))) +
        probePhase low high φ true ^ (n + 1) •
          ApplyGate (HadamardN (n + 1)) (Ket (fun _ : Fin (n + 1) => true))) := by
  simp only [parallelWord, entangledInput, run_gate, run_nil, apply_gate_smul, apply_gate_add,
    parallel_query_ket, ZeroStr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The parallel experiment returns one Born probability per observed X-basis word. -/
def parallelProbability {n : ℕ} (low high φ : ℝ) (ψ : QState (Reg n)) (z : Reg n) : ℝ :=
  BornProb (Run 1 (parallelWord n low high φ) ψ) z

section Sequential

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Each successive control operation is preceded by one new use of the probe. -/
def queryControls : List (Matrix I I ℂ) → Circuit I
  | [] => []
  | V :: rest => Step.query :: Step.gate V :: queryControls rest

/-- The chronological product of the query-control pairs in Figure 2. -/
def sequentialProduct (U : Matrix I I ℂ) : List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | V :: rest => sequentialProduct U rest * (V * U)

/-- The circuit executes the corresponding time-ordered product on the full register. -/
theorem run_query_controls (U : Matrix I I ℂ) (controls : List (Matrix I I ℂ))
    (ψ : QState I) :
    Run U (queryControls controls) ψ = ApplyGate (sequentialProduct U controls) ψ := by
  induction controls generalizing ψ with
  | nil => simp [queryControls, sequentialProduct, applyGate_one]
  | cons V rest ih =>
    simp [queryControls, sequentialProduct, ih, applyGate_mul]

/-- With the initial control V₀, the circuit is Vₙ U ⋯ V₁ U V₀ and uses exactly n queries. -/
theorem sequential_word (U V₀ : Matrix I I ℂ) (controls : List (Matrix I I ℂ))
    (ψ : QState I) :
    Run U (Step.gate V₀ :: queryControls controls) ψ =
      ApplyGate (sequentialProduct U controls * V₀) ψ ∧
    QueryCount (Step.gate V₀ :: queryControls controls) = controls.length := by
  refine ⟨by rw [run_gate, run_query_controls, applyGate_mul], ?_⟩
  induction controls with
  | nil => rfl
  | cons V rest ih => simpa [queryControls] using ih

end Sequential

end Qatlib.Papers.QuantumMetro05.ProbeCircuits
