/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockUniformCompiler
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawPaddedClock

@[expose] public section

/-!
# The uniform five-local reduction with restored output

For [AharonovEtAl2007Adiabatic], Theorem 3.1 and Lemma 3.10, the
same padded circuit is compiled on the fixed native controller and used
in the physical adiabatic evolution. The available time-energy estimate
has exponent parameters corresponding to δ = 1 and hence also gives
the stated power bounds for δ ≥ 1.
-/

set_option autoImplicit false

noncomputable section

open Matrix Turing
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit

/-- A common reciprocal accuracy budget connects the uniform compiler's
terminal tape to the actual normalized Hamiltonians, exact local terms,
unconditional restored error, and time-energy estimate. -/
theorem uniform_reduction {g : ℕ} (c : SourceCircuit g) (ε δ : ℝ) (hε : 0 < ε) (hδ : 1 ≤ δ)
    (identity : Fin g) (table : Fin g → GateBits → GateBits → ℂ)
    (hTable : ∀ (l : Fin c.length) row col, (c.gates l).W row col = table (c.labels l) row col)
    (hId : ∀ row col, (1 : Matrix GateBits GateBits ℂ) row col = table identity row col) :
    ∃ (q : ℕ) (hq : 1 ≤ q), 1 / (q : ℝ) ≤ ε ∧ (q : ℝ) ≤ 2 / min ε 1 ∧
      let pc := c.padded q hq identity
      let m := (normalize pc.keys).1
      let T := 7344 * (pc.length : ℝ) ^ 6 / ((1 / (q : ℝ)) / 2)
      let ρ := partialTrace (ketDensity (sourceHistoryEvolution m pc.length pc.two_le pc.normalized T))
      let ext := Uniform.spare (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q).stk
      let stop := Uniform.terminal identity ext pc.output
      let steps := 1 + c.padWork q + 1 + time pc.keys pc.tags pc.stencils + 1
      let out := stop.stk Uniform.outputPort
      let last := pc.addresses.tail
      let first := ClockTermCode.clockInit :: last.drop pc.length
      let term := ClockTermCode.sourceMatrix pc.two_le pc.normalized
      Uniform.At identity steps (Uniform.initial identity c.input q) stop ∧
      out = pc.output ∧
      steps ≤ 1040063 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 ∧
      (∀ (l : Fin pc.length) row col, (pc.gates l).W row col = table (pc.labels l) row col) ∧
      out.filterMap readAddress = ClockTermCode.encode (.clockInit :: last) ∧
      (first.map term).sum = (Hinit m pc.length pc.two_le).mat ∧
      (last.map term).sum = (sourceFinal m pc.length pc.two_le pc.normalized).mat ∧
      (∀ a ∈ first ++ last,
        Fintype.card (LocalClockBasis a.computationWires (a.clockWires pc.two_le)) ≤ 32 ∧
          embedClockKernel a.computationWires (a.clockWires pc.two_le)
            (localClockKernel a.computationWires (a.clockWires pc.two_le) (term a)) = term a) ∧
      0 < T ∧
      StateClose (restoreOp c.width pc.keys * ρ * (restoreOp c.width pc.keys)ᴴ)
        (alpha c.gates c.length) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePath m pc.length pc.two_le pc.normalized s).mat‖) '' Set.Icc 0 1) ≤
        9400320 * (c.length : ℝ) ^ (5 + 2 * δ) * (2 / min ε 1) ^ (5 + 3 * δ) := by
  obtain ⟨q, hq, hErr, hBudget⟩ := reciprocal_budget ε hε
  refine ⟨q, hq, hErr, hBudget, ?_⟩
  obtain ⟨hRun, hOut, hSteps⟩ := c.uniform_compile q hq identity
  obtain ⟨hAddr, hInit, hFinal, hLocal⟩ := c.compiled_padding_endpoints q hq identity
  obtain ⟨⟨hHerm, hClose⟩, hCost⟩ := c.compiled_padding_readout q hq identity
  have hqReal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hT : 0 < 7344 * ((c.padded q hq identity).length : ℝ) ^ 6 / ((1 / (q : ℝ)) / 2) := by
    have hL : 0 < (c.padded q hq identity).length :=
      lt_of_lt_of_le (by decide : 0 < 2) (c.padded q hq identity).two_le
    positivity
  refine ⟨hRun, hOut, hSteps, c.padded_table q hq identity table hTable hId,
    ?_, hInit, hFinal, hLocal, hT, ?_, hCost.trans ?_⟩
  · rw [hOut]
    exact hAddr
  · rw [← c.compiled_padding_restoration q hq identity]
    exact ⟨hHerm, hClose.trans hErr⟩
  · let B := 2 / min ε 1
    have hL : (1 : ℝ) ≤ (c.length : ℝ) := by
      exact_mod_cast (le_trans (by decide : 1 ≤ 2) c.two_le)
    have hB : 1 ≤ B := hqReal.trans hBudget
    have hl := Real.rpow_le_rpow_of_exponent_le hL (show ((7 : ℕ) : ℝ) ≤ 5 + 2 * δ by
      push_cast
      linarith)
    have hb := Real.rpow_le_rpow_of_exponent_le hB (show ((8 : ℕ) : ℝ) ≤ 5 + 3 * δ by
      push_cast
      linarith)
    rw [Real.rpow_natCast] at hl hb
    have hqB : (q : ℝ) ^ 8 ≤ B ^ (5 + 3 * δ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hBudget 8).trans hb
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hqB (by positivity) (by positivity)

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit
