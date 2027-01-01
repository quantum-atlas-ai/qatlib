/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Clifford and T realization of a relative Toffoli

The uncomputation comparison in Section V A of [GluzaEtAl2024ImagDBrak]
uses a Margolus gate. Its four real rotations have Clifford and T
implementations with opposite scalar phases. Cancelling those phases
gives equality on the full register. The alphabet keeps the native CZ,
the Clifford phases S and S† and both signs of T visible in the word.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

namespace FlagErase

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

private theorem phase_transform (x : ℝ) :
    phaseS * Hadamard * Rz (2*x) * Hadamard * phaseSᴴ =
      Complex.exp ((x:ℂ)*Complex.I) • qubitEulerRotation (-(2*x)) := by
  let w := Complex.exp ((x:ℂ)*Complex.I)
  let z := Complex.exp (((2*x:ℝ):ℂ)*Complex.I)
  have h₁ : w * ((Real.cos x : ℂ) - Real.sin x * Complex.I) = 1 := by
    have hs := Complex.exp_ofReal_mul_I (-x)
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg, neg_mul,
      neg_mul, ← sub_eq_add_neg] at hs
    unfold w
    rw [← hs, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h₂ : w * ((Real.cos x : ℂ) + Real.sin x * Complex.I) = z := by
    unfold w z
    rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  have hcos : w * (Real.cos x : ℂ) = (1 + z) / 2 := by
    linear_combination h₁ / 2 + h₂ / 2
  have hsin : w * (Real.sin x : ℂ) = Complex.I * (1 - z) / 2 := by
    linear_combination (Complex.I/2) * h₁ - (Complex.I/2) * h₂ +
      (w * (Real.sin x : ℂ)) * Complex.I_sq
  ext i j
  cases i <;> cases j <;>
    simp [phaseS, Matrix.mul_apply, Hadamard, Rz, RCLike.star_def,
      show -(2*x)/2 = -x by ring]
  all_goals
    unfold w z at hcos hsin
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.ofReal_sin] at hcos hsin
    ring_nf at hcos hsin ⊢
    norm_num [sqrt2_sq]
    first | linear_combination -hcos | linear_combination -hsin

/-- The native alphabet for the two flag-erasure methods. A true bit on
a phase instruction selects the inverse. S and S† are Clifford gates.
Both signs of T contribute one T gate. -/
inductive Instruction (N : ℕ) where
  | h (w : Fin N)
  | x (w : Fin N)
  | s (w : Fin N) (inverse : Bool)
  | t (w : Fin N) (inverse : Bool)
  | cz (a b : Fin N)

variable {N : ℕ}

/-- Interpret a native gate in the library's local reflection vocabulary.
CZ is represented by its Hadamard-conjugated CNOT matrix. -/
def Instruction.lower : Instruction N → List (ReflectionGate N)
  | .h w => [.inl (w, Hadamard)]
  | .x w => [.inl (w, PauliX)]
  | .s w inv => [.inl (w, if inv then phaseSᴴ else phaseS)]
  | .t w inv => [.inl (w, if inv then tGateᴴ else tGate)]
  | .cz a b => feedback a b true

/-- Interpret a native word in execution order, with its first entry acting first. -/
def lower (w : List (Instruction N)) : List (ReflectionGate N) :=
  w.flatMap Instruction.lower

/-- Count the CZ entries of the native word. -/
def czCount (w : List (Instruction N)) : ℕ :=
  (w.filter fun g => match g with | .cz _ _ => true | _ => false).length

/-- Count all T and T† entries of the native word. -/
def tCount (w : List (Instruction N)) : ℕ :=
  (w.filter fun g => match g with | .t _ _ => true | _ => false).length

/-- The two-wire instruction applies a minus sign precisely when both
controls are set. The other wires are left unchanged. -/
theorem cz_action (a b : Fin N) (hab : a ≠ b) (x : Reg N) :
    Run 1 (reflectionCompile (lower [.cz a b])) (Ket x) =
      (if x a && x b then (-1 : ℂ) else 1) • Ket x := by
  simpa [lower, Instruction.lower] using feedback_action a b hab true x

/-- A Clifford change of basis around one T or T† pulse. -/
def rotationWord (t : Fin N) (inv : Bool) : List (Instruction N) :=
  [.s t true, .h t, .t t inv, .h t, .s t false]

/-- Hadamards around a native CZ implement a controlled X. -/
def cnotWord (c t : Fin N) : List (Instruction N) :=
  [.h t, .cz c t, .h t]

/-- Clifford and T word implementing the self-adjoint relative Toffoli
used for coherent uncomputation of a conjunction. -/
def margolus (a b t : Fin N) : List (Instruction N) :=
  rotationWord t false ++ cnotWord b t ++ rotationWord t false ++ cnotWord a t ++
    rotationWord t true ++ cnotWord b t ++ rotationWord t true

/-- The coherent erasure uses exactly three CZs and four T or T† gates. -/
theorem margolus_counts (a b t : Fin N) :
    czCount (margolus a b t) = 3 ∧ tCount (margolus a b t) = 4 := ⟨rfl, rfl⟩

private theorem wire_smul (t : Fin N) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    wireGate N t (c • A) = c • wireGate N t A := by
  ext i j
  simp only [wireGate_apply, Matrix.smul_apply]
  split <;> simp

private def ω := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
private def A := qubitEulerRotation (-Real.pi/4)

private theorem turn_forward (t : Fin N) :
    reflectionProgramMatrix (lower (rotationWord t false)) = ω • wireGate N t A := by
  have h := phase_transform (Real.pi/8)
  rw [show 2 * (Real.pi/8) = Real.pi/4 by ring, ← neg_div] at h
  simp only [rotationWord, lower, List.flatMap_cons, List.flatMap_nil, Instruction.lower,
    List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte,
    reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul, wireGate_mul]
  rw [tGate, h, wire_smul]
  rfl

private theorem turn_reverse (t : Fin N) :
    reflectionProgramMatrix (lower (rotationWord t true)) = star ω • wireGate N t Aᴴ := by
  have h := congrArg Matrix.conjTranspose (turn_forward t)
  rw [Matrix.conjTranspose_smul, wireGate_conjTranspose] at h
  refine Eq.trans ?_ h
  simp only [rotationWord, lower, List.flatMap_cons, List.flatMap_nil, Instruction.lower,
    List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte,
    reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul, Matrix.conjTranspose_mul,
    wireGate_conjTranspose, hadamard_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem flip_matrix (a t : Fin N) :
    reflectionProgramMatrix (lower (cnotWord a t)) = cnotGate N a t := by
  have hh : wireGate N t Hadamard * wireGate N t Hadamard = 1 := by
    rw [wireGate_mul, hadamard_mul_self, wireGate_one]
  simp only [cnotWord, lower, List.flatMap_cons, List.flatMap_nil, Instruction.lower, feedback,
    List.cons_append, List.nil_append, ↓reduceIte, reflectionProgramMatrix,
    reflectionGateMatrix, Matrix.one_mul, hh, Matrix.mul_assoc, Matrix.mul_one]

private theorem lower_append (u v : List (Instruction N)) :
    lower (u ++ v) = lower u ++ lower v := by simp [lower]

private theorem adjoint_unitary {U : Matrix Bool Bool ℂ} (hU : U ∈ unitaryGroup Bool ℂ) :
    Uᴴ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private theorem rotation_legal (t : Fin N) (inv : Bool) :
    reflectionLegal (lower (rotationWord t inv)) := by
  cases inv <;> simp [lower, rotationWord, Instruction.lower, reflectionLegal,
    reflectionGateLegal, hadamard_unitary, phaseS_unitary, tGate_mem_unitary,
    adjoint_unitary phaseS_unitary, adjoint_unitary tGate_mem_unitary]

private theorem cnot_legal (a t : Fin N) (h : a ≠ t) :
    reflectionLegal (lower (cnotWord a t)) := by
  simp [lower, cnotWord, Instruction.lower, feedback, reflectionLegal, reflectionGateLegal,
    hadamard_unitary, h]

/-- Every listed instruction is legal on the indicated distinct wires. -/
theorem margolus_legal (a b t : Fin N) (hat : a ≠ t) (hbt : b ≠ t) :
    reflectionLegal (lower (margolus a b t)) := by
  simp only [margolus, lower_append, reflectionLegal_append, rotation_legal,
    cnot_legal a t hat, cnot_legal b t hbt, and_self]

/-- Exact register matrix of the counted word. Two forward and two reverse
rotations cancel their phases on the entire register, including a dirty target. -/
theorem margolus_matrix (a b t : Fin N) :
    reflectionProgramMatrix (lower (margolus a b t)) =
      reflectionProgramMatrix (reflectionAdjoint (sourceRelativeToffoliSteps a b t)) := by
  have hu : star ω * ω = 1 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      ω, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [sourceRelativeToffoliSteps_adjoint]
  simp only [margolus, lower_append, reflectionProgramMatrix_append, turn_forward,
    turn_reverse, flip_matrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sourceRelativeToffoliSteps, reflectionProgramMatrix, reflectionGateMatrix,
    Matrix.one_mul, Matrix.mul_assoc]
  have hu' : ω * star ω = 1 := (mul_comm _ _).trans hu
  simp only [mul_assoc]
  rw [← mul_assoc ω (star ω), hu', one_mul, hu', one_smul]
  rfl

end FlagErase

end Qatlib.Papers.ImagDBrak24.MainResults
