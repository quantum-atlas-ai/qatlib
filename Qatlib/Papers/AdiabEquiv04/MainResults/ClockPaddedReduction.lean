/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.RawPaddedClock

@[expose] public section

/-!
# The same epsilon-padded input determines the compiled and evolved endpoints

The reciprocal-accuracy witness in [AharonovEtAl2007Adiabatic],
Lemma 3.10, drives both parts of Theorem 3.1 in the fixed finite gate
representation. The normalized model can allocate idle wire slots.
The restoration on the physical output is a supported basis map.
-/

set_option autoImplicit false

noncomputable section

open Matrix Turing
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit

/-- A positive target error determines a common padding budget for the
native endpoint compiler, the term matrices, and the physical readout.
The native bound begins once the computable padded word is supplied. -/
theorem padded_reduction {g : ℕ} (c : SourceCircuit g) (ε : ℝ) (hε : 0 < ε)
    (identity : Fin g)
    (table : Fin g → GateBits → GateBits → ℂ)
    (hTable : ∀ (l : Fin c.length) row col, (c.gates l).W row col = table (c.labels l) row col)
    (hId : ∀ row col, (1 : Matrix GateBits GateBits ℂ) row col = table identity row col) :
    ∃ (q : ℕ) (hq : 1 ≤ q), (q : ℝ) ≤ 2 / min ε 1 ∧
      let pc := c.padded q hq identity
      let m := (normalize pc.keys).1
      let T := 7344 * (pc.length : ℝ) ^ 6 / ((1 / (q : ℝ)) / 2)
      let ρ := partialTrace
        (ketDensity (sourceHistoryEvolution m pc.length pc.two_le pc.normalized T))
      At (time pc.keys pc.tags pc.stencils)
        (initList (machine g) (paddedInputWord c.keys c.tags q identity))
        (haltList (machine g) pc.output) ∧
      time pc.keys pc.tags pc.stencils ≤
        1040000 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 ∧
      (∀ (l : Fin pc.length) row col, (pc.gates l).W row col = table (pc.labels l) row col) ∧
      StateClose (restoreOp c.width pc.keys * ρ * (restoreOp c.width pc.keys)ᴴ)
        (alpha c.gates c.length) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePath m pc.length pc.two_le pc.normalized s).mat‖) ''
        Set.Icc 0 1) ≤ 9400320 * (c.length : ℝ) ^ 7 * (q : ℝ) ^ 8 := by
  obtain ⟨q, hq, hErr, hBudget⟩ := reciprocal_budget ε hε
  refine ⟨q, hq, hBudget, ?_⟩
  obtain ⟨hCompile, hTime⟩ := c.padded_compile q hq identity
  obtain ⟨⟨hHerm, hClose⟩, hCost⟩ := c.compiled_padding_readout q hq identity
  refine ⟨hCompile, hTime, c.padded_table q hq identity table hTable hId, ?_, hCost⟩
  rw [← c.compiled_padding_restoration q hq identity]
  exact ⟨hHerm, hClose.trans hErr⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit
