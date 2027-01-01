/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.Margolus
public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Replacing a coherent flag erasure by measurement

Section V A of [GluzaEtAl2024ImagDBrak] compares the costs per
intermediate control value. On a computed clean flag a measurement
and conditional CZ give the same restored state as a Margolus inverse,
with probability one half for each record. The expectation for each flag
also follows from the actual Born distribution of a reflection circuit.
This comparison excludes both preparation of the flags and synthesis of
the central continuously parameterized phase.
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
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost

variable {N : ℕ}

/-- Gates after a computational-basis readout. A one outcome requires a
reset X on the flag and a CZ phase correction on the two controls. -/
def postReadout (a b t : Fin N) (m : Bool) : List (Instruction N) :=
  if m then [.x t, .cz a b] else []

/-- The chronological list of unitary gates in one branch. A computational
measurement takes place between the first Hadamard and the remaining gates. -/
def measuredGates (a b t : Fin N) (m : Bool) : List (Instruction N) :=
  .h t :: postReadout a b t m

/-- Exact CZ and T counts of a measured branch, including readout and reset. -/
theorem measured_counts (a b t : Fin N) (m : Bool) :
    czCount (measuredGates a b t m) = (if m then 1 else 0) ∧
      tCount (measuredGates a b t m) = 0 := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- The addressed Clifford operations in each branch are legal. -/
theorem measured_legal (a b t : Fin N) (hab : a ≠ b) (m : Bool) :
    reflectionLegal (lower (measuredGates a b t m)) := by
  cases m <;> simp [measuredGates, postReadout, lower, Instruction.lower, feedback,
    reflectionLegal, reflectionGateLegal, hab, hadamard_unitary, pauliX_unitary]

private theorem reset_factor (m : Bool) :
    measureReset m = (if m then PauliX else 1) * Matrix.single m m 1 * Hadamard := by
  ext i j
  cases m <;> cases i <;>
    simp [measureReset, Matrix.mul_apply, Matrix.single, PauliX, permMatrix]

/-- Insert the computational measurement projector between the two parts
of the native word. This gives precisely the existing recovery operator. -/
theorem measured_matrix (a b t : Fin N) (m : Bool) :
    reflectionProgramMatrix (lower (postReadout a b t m)) *
      wireGate N t (Matrix.single m m 1) * reflectionProgramMatrix (lower [.h t]) =
      recover a b t m := by
  have hafter : reflectionProgramMatrix (lower (postReadout a b t m)) =
      reflectionProgramMatrix (feedback a b m) * wireGate N t (if m then PauliX else 1) := by
    cases m <;> simp [postReadout, lower, Instruction.lower, feedback, reflectionProgramMatrix,
      reflectionGateMatrix, wireGate_one]
  have hbefore : reflectionProgramMatrix (lower [.h t]) = wireGate N t Hadamard := by
    simp [lower, Instruction.lower, reflectionProgramMatrix, reflectionGateMatrix]
  rw [hafter, hbefore, Matrix.mul_assoc (reflectionProgramMatrix (feedback a b m)),
    wireGate_mul, Matrix.mul_assoc, wireGate_mul, recover, reset_factor]

/-- On arbitrary superpositions with the target initially zero, both methods
restore the input after the same AND computation. Each measured branch has
the same positive scalar, so the correction preserves relative phases. -/
theorem erase_clean (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState (Reg N)) (hclean : ∀ x, x t = true → ψ x = 0) :
    let φ := Run 1 (reflectionCompile (sourceRelativeToffoliSteps a b t)) ψ
    ApplyGate (reflectionProgramMatrix (lower (margolus a b t))) φ = ψ ∧
      ∀ m, ApplyGate (recover a b t m) φ = (Real.sqrt 2 : ℂ)⁻¹ • ψ := by
  intro φ
  constructor
  · have hl := sourceRelativeToffoliSteps_legal a b t hat hbt
    have hu := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hl)
    rw [Matrix.star_eq_conjTranspose] at hu
    unfold φ
    rw [margolus_matrix, reflectionAdjoint_matrix _ hl, run_reflectionCompile,
      ← applyGate_mul, hu]
    exact Matrix.one_mulVec _
  · intro m
    unfold φ
    rw [state_ket_expansion ψ, run_reflectionCompile_sum, ApplyGate, Matrix.mulVec_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [run_reflectionCompile_smul, Matrix.mulVec_smul]
    cases hx : x t with
    | true => simp [hclean x hx]
    | false =>
      change ψ x • ApplyGate (recover a b t m)
        (Run 1 (reflectionCompile (sourceRelativeToffoliSteps a b t)) (Ket x)) = _
      rw [recover_clean a b t hab hat hbt m x hx]
      exact smul_comm _ _ _

/-- Born probability of either branch of a standalone measured erasure. -/
theorem erase_clean_mass (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {ψ : QState (Reg N)} (hψ : Normalized ψ) (hclean : ∀ x, x t = true → ψ x = 0)
    (m : Bool) :
    let φ := Run 1 (reflectionCompile (sourceRelativeToffoliSteps a b t)) ψ
    ∑ y, ‖ApplyGate (recover a b t m) φ y‖^2 = 1/2 := by
  dsimp only
  rw [(erase_clean a b t hab hat hbt ψ hclean).2 m]
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, show ∑ y, ‖ψ y‖^2 = 1 from hψ]
  rw [mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
    sq_abs, Real.sq_sqrt (by norm_num), one_div]

private theorem one_mean (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) (i : Fin (n-1)) :
    let a := (controls n i).1
    let b := (controls n i).2
    let t := reflectionWorkWire n i
    ∑ bits, branchMass n hn r ψ bits * (czCount (measuredGates a b t (bits i)) : ℝ) =
      1/2 := by
  intro a b t
  have hd (bits : Reg (n-1)) : correctionCost n bits (i.val + 1) =
      correctionCost n bits i.val + czCount (measuredGates a b t (bits i)) := by
    rw [correctionCost, dite_eq_left i.isLt, (measured_counts _ _ _ _).1, feedback_cost]
  have hs := mean_corrections n hn r hψ (i.val + 1) i.isLt
  simp only [hd, Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib,
    mean_corrections n hn r hψ i.val i.isLt.le] at hs
  linarith only [hs]

/-- Per-flag comparison in the full reflection on an arbitrary normalized
input. The coherent word is the adjoint of the actual rung. The measured
word implements the recovery operator of the same rung with no T gates,
and costs half a CZ in expectation over the circuit's Born records. -/
theorem reflection_flag_cost (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) (i : Fin (n-1)) :
    let a := (controls n i).1
    let b := (controls n i).2
    let t := reflectionWorkWire n i
    let old := margolus a b t
    reflectionLegal (lower old) ∧
      reflectionProgramMatrix (lower old) = reflectionProgramMatrix (reflectionAdjoint (andRung n i)) ∧
      czCount old = 3 ∧ tCount old = 4 ∧
      (∀ m, reflectionLegal (lower (measuredGates a b t m)) ∧
        reflectionProgramMatrix (lower (postReadout a b t m)) *
          wireGate _ t (Matrix.single m m 1) * reflectionProgramMatrix (lower [.h t]) =
          recover a b t m ∧ tCount (measuredGates a b t m) = 0) ∧
      ∑ bits, branchMass n hn r ψ bits * (czCount (measuredGates a b t (bits i)) : ℝ) =
        1/2 := by
  intro a b t old
  obtain ⟨hab, hat, hbt⟩ := controls_distinct n i
  refine ⟨margolus_legal a b t hat hbt, ?_, (margolus_counts a b t).1,
    (margolus_counts a b t).2, fun m => ⟨measured_legal a b t hab m,
      measured_matrix a b t m, (measured_counts a b t m).2⟩, one_mean n hn r hψ i⟩
  rw [andRung_eq]
  exact margolus_matrix a b t

end FlagErase

end Qatlib.Papers.ImagDBrak24.MainResults
