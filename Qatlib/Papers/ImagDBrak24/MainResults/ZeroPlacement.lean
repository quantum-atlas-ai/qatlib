/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ZeroPrograms
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.FinRange

/-!
# Clean placement for the source reflection

A register of n data bits precedes s clean work bits. We compare a
complete executable trace on the larger register to the matrix exponential
on the data alone. The embedding identity also holds for any untouched
reference system.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ZeroPlacement

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open ZeroControls
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
  (referenceMatrix reference_matrix_ket)

variable {n s k : ℕ}

/-- Canonical list of all n data sites before s work sites. -/
def sites (n s : ℕ) : List (Fin (n+s)) := List.ofFn (@Fin.castAdd n s)

/-- Embed a basis address by appending s zero bits. -/
def place (s : ℕ) (x : Reg n) : Reg (n+s) := Fin.append x fun _ => false

/-- The rectangular matrix appending an all-zero work register. -/
def embedding (n s : ℕ) : Matrix (Reg (n+s)) (Reg n) ℂ :=
  Matrix.of fun y x => Ket (place s x) y

/-- Embedding preserves inner products. -/
theorem isometry (n s : ℕ) : (embedding n s)ᴴ * embedding n s = 1 := by
  have hinj : Function.Injective (@place n s) := by
    intro x y h
    funext i
    simpa only [place, Fin.append_left] using congrFun h (i.castAdd s)
  ext x y
  rw [Matrix.one_apply]
  change Qatlib.Foundations.PureStateMath.Inner (Ket (place s x)) (Ket (place s y)) = _
  simp only [inner_ket_ket, hinj.eq_iff]

/-- On clean placement, testing every data wire detects the original zero state. -/
theorem zero_test (s : ℕ) (x : Reg n) :
    zeroAddress (sites n s) (place s x) = true ↔
      x = Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase.zeroAddress n := by
  rw [zero_iff]
  constructor
  · intro h
    funext i
    change x i = false
    simpa only [place, Fin.append_left] using h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · rintro rfl i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact Fin.append_left _ _ j

private theorem column {I J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (x : J) : M *ᵥ Ket x = fun i => M i x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- A zero-address branch realizes the exact exponential of the zero projector.
The block identity states both the phase action and the return of all clean bits. -/
theorem realizes {w : Trace (n+s)} {θ : ℝ} {m : Bool} {t : Fin (n+s)}
    (h : ∀ x : Reg n, Acts w (.mcp θ m) t k (place s x)
      (zeroAddress (sites n s) (place s x))) :
    effect w * embedding n s = scale k • (embedding n s * referenceMatrix n θ) := by
  ext y x
  have hx := h x
  simp only [Acts, output, Function.update_eq_self, phaseValue, zero_test] at hx
  have he := reference_matrix_ket n θ x
  rw [ApplyGate, column] at he
  rw [Matrix.smul_apply]
  change ApplyGate (effect w) (Ket (place s x)) y =
    scale k • (embedding n s *ᵥ (fun z => referenceMatrix n θ z x)) y
  rw [hx, he, Matrix.mulVec_smul, column, Pi.smul_apply, Pi.smul_apply, smul_smul]
  rfl

/-- The same physical circuit acts correctly on inputs entangled with an
arbitrary finite reference. The scale belongs to the specified record. -/
theorem with_reference {w : Trace (n+s)} {θ : ℝ}
    (h : effect w * embedding n s = scale k • (embedding n s * referenceMatrix n θ))
    {R : Type} [Fintype R] [DecidableEq R] (ψ : QState (Reg n × R)) :
    ApplyGate (effect w ⊗ₖ (1 : Matrix R R ℂ))
      ((embedding n s ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) =
    scale k • ((embedding n s ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
      ApplyGate (referenceMatrix n θ ⊗ₖ (1 : Matrix R R ℂ)) ψ) := by
  rw [ApplyGate, ApplyGate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h,
    Matrix.smul_kronecker, Matrix.smul_mulVec]

end Qatlib.Papers.ImagDBrak24.MainResults.ZeroPlacement
