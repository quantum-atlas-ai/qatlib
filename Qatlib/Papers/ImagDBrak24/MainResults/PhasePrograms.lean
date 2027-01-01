/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.NativeLadder

/-!
# Coherent and measured phase programs with a temporary last flag

The all-zero phase of Eqs. (208) and (210) in [GluzaEtAl2024ImagDBrak]
uses one `Rz` pulse in both circuits. Here every conjunction target is
initially clean, including the last flag. A relative Toffoli suffices on
each such target. No synthesized T cost is assumed for the variable phase.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.PhasePrograms

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open FlagErase PhaseTrace
open NativeLadder

/-- Compute all flags, then apply the sole variable-angle phase to the last one. -/
def prepare (n : ℕ) (hn : 2 ≤ n) (r : ℝ) : Trace (n + (n-1)) :=
  flips n n ++ climb n (n-1) ++ [.phase (lastFlag n hn) r]

/-- Every computed flag, including the last one, costs four T gates. -/
theorem prepare_spec (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    Costs (prepare n hn r) (4*(n-1)) (3*(n-1)) 0 1 ∧
    effect (prepare n hn r) = reflectionProgramMatrix (prefixProgram n hn r) := by
  obtain ⟨hf,he⟩ := flips_spec n n
  obtain ⟨hc,hm⟩ := climb_spec n (n-1) le_rfl
  have h := (hf.append hc).append (phase_cost (lastFlag n hn) r)
  simp only [zero_add, add_zero] at h
  refine ⟨h,?_⟩
  rw [prepare, prefixProgram, effect_append, effect_append, reflectionProgramMatrix_append,
    reflectionProgramMatrix_append, he, hm]
  rfl

/-- Coherently undo the full ladder before changing the data basis back. -/
def reversible (n : ℕ) (hn : 2 ≤ n) (r : ℝ) : Trace (n + (n-1)) :=
  prepare n hn r ++ descend n (n-1) ++ flips n n

/-- The complete coherent physical program, with all work bits restored
on arbitrary inputs, uses `8(n−1)` T gates and one variable phase. -/
theorem reversible_spec (n : ℕ) (hn : 2 ≤ n) (r : ℝ) :
    Costs (reversible n hn r) (8*(n-1)) (6*(n-1)) 0 1 ∧
    ∀ ψ : QState (Reg n), ApplyGate (effect (reversible n hn r)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ) := by
  obtain ⟨hp,he⟩ := prepare_spec n hn r
  obtain ⟨hd,ha⟩ := descend_spec n (n-1) le_rfl
  obtain ⟨hf,hf'⟩ := flips_spec n n
  constructor
  · rw [show 8*(n-1) = 4*(n-1)+4*(n-1) by omega, show 6*(n-1) = 3*(n-1)+3*(n-1) by omega]
    exact (hp.append hd).append hf
  · intro ψ
    rw [reversible, effect_append, effect_append, he, ha, hf', ← phase_program_run n hn r ψ,
      run_reflectionCompile, phaseProgram, reflectionProgramMatrix_append,
      reflectionProgramMatrix_append]
    rfl

/-- Measure the flags in reverse order instead of coherently undoing them. -/
def measured (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n-1)) : Trace (n + (n-1)) :=
  prepare n hn r ++ readBack n bits (n-1) ++ flips n n

/-- The native branch matrix agrees with the original measurement tree.
Every branch uses `4(n−1)` T gates and one variable phase. -/
theorem measured_spec (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (bits : Reg (n-1)) :
    Costs (measured n hn r bits) (4*(n-1)) (branchCost n hn r bits) (n-1) 1 ∧
    ∀ ψ : QState (Reg n), ApplyGate (effect (measured n hn r bits)) (reflectionEmbed n ψ) =
      branch n hn r bits ψ := by
  obtain ⟨hp,he⟩ := prepare_spec n hn r
  obtain ⟨hd,ha⟩ := readback_spec n bits (n-1) le_rfl
  obtain ⟨hf,hf'⟩ := flips_spec n n
  constructor
  · rw [branch_cost]
    have h := (hp.append hd).append hf
    simpa only [measured, zero_add, add_zero] using h
  · intro ψ
    rw [measured, effect_append, effect_append, he, ha, hf', applyGate_mul, applyGate_mul,
      branch, run_reflectionCompile, run_reflectionCompile]
    rfl

/-- All records have the same unnormalized amplitude and the same restored
flags. Their Born probabilities sum to one without postselection. -/
theorem measured_clean (n : ℕ) (hn : 2 ≤ n) (r : ℝ) {ψ : QState (Reg n)}
    (hψ : Normalized ψ) :
    (∀ bits, ApplyGate (effect (measured n hn r bits)) (reflectionEmbed n ψ) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ (n-1) •
        reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ)) ∧
    (∑ bits : Reg (n-1), ∑ y, ‖ApplyGate (effect (measured n hn r bits))
      (reflectionEmbed n ψ) y‖ ^ 2) = 1 := by
  constructor
  · exact fun bits => ((measured_spec n hn r bits).2 ψ).trans (branch_exact n hn r bits ψ)
  · simp only [(measured_spec n hn r _).2]
    exact mass_total n hn r hψ

end Qatlib.Papers.ImagDBrak24.MainResults.PhasePrograms
