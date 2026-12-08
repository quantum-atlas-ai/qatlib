/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingAssembly

@[expose] public section

/-!
# Classical cost of the padding stages and the endpoint compiler

The input tape constructed by the separate padding stages is the word
accepted by the endpoint compiler. The sum of their certified transition
counts is polynomial in the original word length and the padded count.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- The compiler's input is the padded word and its stage cost can be added to preprocessing. -/
theorem compile_cost {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let pc := c.padded q hq identity
    let steps := time pc.keys pc.tags pc.stencils
    At steps (Turing.initList (machine g) pc.input) (Turing.haltList (machine g) pc.output) ∧
    c.padWork q + steps ≤
      1040060 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 := by
  intro pc steps
  let B := (c.paddedLength q + 1) * (c.input.length + 1)
  have hcomp := c.padded_compile q hq identity
  rw [c.padded_input_word q hq identity] at hcomp
  have hpad : c.padWork q ≤ 60 * B := c.pad_work_le q hq
  have hdom : B ≤ (B + 1) ^ 4 :=
    (Nat.le_succ B).trans (Nat.le_self_pow (by decide) (B + 1))
  refine ⟨hcomp.1, ?_⟩
  calc
    c.padWork q + steps ≤ 60 * (B + 1) ^ 4 + 1040000 * (B + 1) ^ 4 :=
      Nat.add_le_add (hpad.trans (Nat.mul_le_mul_left _ hdom)) hcomp.2
    _ = 1040060 * (B + 1) ^ 4 := by rw [← Nat.add_mul]

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
