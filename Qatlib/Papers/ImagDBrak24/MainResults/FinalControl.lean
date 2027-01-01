/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ExactToffoli

/-!
# The selected target operation after reducing the controls

For MCX the unpaired seven-T Toffoli toggles an arbitrary target. For
MCP the same gate writes a fresh last flag for the pulse of Eq. (210)
of [GluzaEtAl2024ImagDBrak]. The phase is applied to this flag before
measurement and feed-forward. Thus the target is restored and the
intended phase remains on the input, including all spectator wires.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FinalControl

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli

variable {N : ℕ}

/-- MCX uses the target bit. MCP takes a real angle and the final recorded outcome. -/
inductive Job where
  | mcx
  | mcp (θ : ℝ) (outcome : Bool)

/-- Amplitude contributed by one record of `k` temporary AND erasures. -/
def scale (k : ℕ) : ℂ := (Real.sqrt 2 : ℂ)⁻¹ ^ k

/-- The final flag must be clean for a phase, but MCX accepts both target values. -/
def Ready : Job → Bool → Prop
  | .mcx, _ => True
  | .mcp _ _, b => b = false

/-- A phase operation needs an extra flag measurement and an arbitrary phase. -/
def extra : Job → ℕ
  | .mcx => 0
  | .mcp _ _ => 1

/-- Number of CZ corrections used by the final flag erasure. -/
def feedbackCount : Job → ℕ
  | .mcx => 0
  | .mcp _ m => if m then 1 else 0

/-- Physical output bit. The phase operation restores its temporary flag. -/
def output : Job → Bool → Bool → Bool
  | .mcx, active, b => b ^^ active
  | .mcp _ _, _, b => b

/-- The unit-modulus scalar on a computational basis vector. -/
def phaseValue : Job → Bool → ℂ
  | .mcx, _ => 1
  | .mcp θ _, active => if active then Complex.exp ((θ:ℂ) * Complex.I) else 1

/-- Final exact Toffoli and, for MCP, the phase pulse and measured erasure. -/
def terminal (a b t : Fin N) : Job → Trace N
  | .mcx => emit (full a b t)
  | .mcp θ m => emit (full a b t) ++ [.phase t θ] ++ erase a b t m

/-- The last unpaired Toffoli contributes seven T gates in both programs. -/
theorem terminal_cost {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (q : Job) :
    Costs (terminal a b t q) 7 (6 + feedbackCount q) (extra q) (extra q) := by
  cases q with
  | mcx => exact full_cost hab hat hbt
  | mcp θ m =>
    exact ((full_cost hab hat hbt).append (phase_cost t θ)).append (erase_cost hab t m)

/-- The phase pulse has the positive sign used by the paper. -/
theorem phase_basis (t : Fin N) (θ : ℝ) (x : Reg N) :
    ApplyGate (effect [.phase t θ]) (Ket x) =
      (if x t then Complex.exp ((θ:ℂ) * Complex.I) else 1) • Ket x := by
  rw [effect, effect, operator, Matrix.one_mul, applyGate_wireGate_ket]
  have hx := Function.update_eq_self t x
  cases h : x t <;> rw [h] at hx <;> simp [Rz, hx]

/-- Exact branch action on a computational basis state. The MCX gate is
phase-free even when the target starts in the one state. -/
theorem terminal_basis {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (q : Job) (x : Reg N) (hr : Ready q (x t)) :
    ApplyGate (effect (terminal a b t q)) (Ket x) =
      (scale (extra q) * phaseValue q (x a && x b)) •
        Ket (Function.update x t (output q (x a && x b) (x t))) := by
  cases q with
  | mcx => simp [terminal, full_basis hab hat hbt, scale, extra, phaseValue, output]
  | mcp θ m =>
    have hx : x t = false := hr
    rw [terminal, effect_append, effect_append, applyGate_mul, applyGate_mul,
      full_basis hab hat hbt, hx, Bool.false_xor, phase_basis, Function.update_self,
      reflectionApplyGate_smul, erase_written hab hat hbt m x hx, smul_smul]
    have hu := Function.update_eq_self t x
    rw [hx] at hu
    simp only [output, hu, scale, extra, pow_one, phaseValue, mul_comm]

end Qatlib.Papers.ImagDBrak24.MainResults.FinalControl
