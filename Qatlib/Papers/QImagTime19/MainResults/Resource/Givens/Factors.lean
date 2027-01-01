/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Align
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary

@[expose] public section

/-!
# Single-qubit factors of a controlled unitary

The circuit pattern is the two-CNOT construction of [BarencoEtAl1995].
For the numerical parameters, use the two reflections from `align_spec`
and retain the determinant phase on the control. The selector uses
arithmetic and real square roots, with fixed gates `X`, `Z` and `H`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

namespace Qubit

variable {U V : Matrix Bool Bool ℂ}

/-- Four entries, each a sum of two complex products. -/
def times (A B : Matrix Bool Bool ℂ) : Run (Matrix Bool Bool ℂ) := ⟨A * B, 4*(6+6+2)⟩

/-- Four sign changes for the imaginary components. -/
def adj (A : Matrix Bool Bool ℂ) : Run (Matrix Bool Bool ℂ) := ⟨Aᴴ, 4⟩

/-- Compute `(w,P,Q,R)` with `P Q R = 1` and `w P X Q X R = U`.
The same adjoint of `D` is used in the alignment and in `R`. -/
def factors (U : Matrix Bool Bool ℂ) :
    Run (ℂ × Matrix Bool Bool ℂ × Matrix Bool Bool ℂ × Matrix Bool Bool ℂ) :=
  (splitPhase U).bind fun p =>
  (align p.2).bind fun D =>
  (adj D).bind fun R =>
  (times D PauliX).bind fun DX =>
  (times DX R).bind fun S =>
  (times p.2 S).bind fun M =>
  (times M PauliZ).bind fun B =>
  (specialRoot B).bind fun T =>
  (times T Hadamard).bind fun P =>
  (adj P).bind fun A =>
  (times A D).bind fun Q => ⟨(p.1,P,Q,R),0⟩

theorem factors_work (U : Matrix Bool Bool ℂ) : (factors U).work ≤ 417 := by
  let W := (splitPhase U).value.2
  let D := (align W).value
  have hD : (align W).work ≤ 7 := by
    dsimp only [align, Run.bind]
    exact direction_work _
  have hs := splitPhase_work U
  have hr := specialRoot_work (W * (D * PauliX * Dᴴ) * PauliZ)
  dsimp only [D,W] at hD hr
  dsimp only [factors, times, adj, Run.bind]
  omega

private theorem conjugate_x {T M : Matrix Bool Bool ℂ}
    (h : T * PauliZ * Tᴴ = M) :
    T * Hadamard * PauliX * (T * Hadamard)ᴴ = M := by
  rw [conjTranspose_mul, hadamard_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc T Hadamard PauliX, Matrix.mul_assoc T (Hadamard * PauliX) Hadamard,
    hadamard_x_conjugation, h]

private theorem cancel_reflection (hV : V ∈ unitaryGroup Bool ℂ) :
    V * PauliX * Vᴴ * (V * PauliX * Vᴴ) = 1 := by
  have hx : PauliX * PauliX = 1 := by
    ext i j
    cases i <;> cases j <;> simp [PauliX, permMatrix, Matrix.mul_apply]
  rw [Matrix.mul_assoc (V * PauliX), ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ,
    show Vᴴ * V = 1 from hV.1, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V,
    hx, Matrix.mul_one, show V * Vᴴ = 1 from hV.2]

/-- Both values of the control select exactly the required matrix,
even when the input has a nontrivial determinant. -/
theorem factors_spec (hU : U ∈ unitaryGroup Bool ℂ) :
    let p := (factors U).value
    let P := p.2.1
    let Q := p.2.2.1
    let R := p.2.2.2
    ‖p.1‖ = 1 ∧ P ∈ unitaryGroup Bool ℂ ∧ Q ∈ unitaryGroup Bool ℂ ∧
      R ∈ unitaryGroup Bool ℂ ∧ P * Q * R = 1 ∧ p.1 • (P * PauliX * Q * PauliX * R) = U := by
  obtain ⟨hw,hW,hd,he⟩ := splitPhase_spec hU
  let W := (splitPhase U).value.2
  let D := (align W).value
  let M := W * (D * PauliX * Dᴴ)
  let T := (specialRoot (M * PauliZ)).value
  let P := T * Hadamard
  have hD : D ∈ unitaryGroup Bool ℂ := align_unitary W
  obtain ⟨hT,hM⟩ := align_spec hW hd
  have hP : P ∈ unitaryGroup Bool ℂ := mul_mem_unitaryGroup hT hadamard_unitary
  have hpx : P * PauliX * Pᴴ = M := conjugate_x hM
  refine ⟨hw,hP,mul_mem_unitaryGroup (adj_unitary hP) hD,adj_unitary hD, ?_, ?_⟩
  · change P * (Pᴴ * D) * Dᴴ = 1
    rw [← Matrix.mul_assoc, show P * Pᴴ = 1 from hP.2, Matrix.one_mul]
    exact hD.2
  · change (splitPhase U).value.1 • (P * PauliX * (Pᴴ * D) * PauliX * Dᴴ) = U
    rw [← Matrix.mul_assoc (P * PauliX), hpx, Matrix.mul_assoc M, Matrix.mul_assoc M]
    change (splitPhase U).value.1 • (W * (D * PauliX * Dᴴ) * (D * PauliX * Dᴴ)) = U
    rw [Matrix.mul_assoc W, cancel_reflection hD, Matrix.mul_one]
    exact he

end Qubit

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
