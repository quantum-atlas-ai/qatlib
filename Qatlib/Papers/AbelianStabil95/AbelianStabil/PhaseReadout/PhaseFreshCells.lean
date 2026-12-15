/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshProgram
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Data

@[expose] public section

/-!
# Addressed adder and comparison cells for phase arithmetic

The five assignments in each cell implement the existing Boolean full
adder and comparison carry. The wire addresses exist before compilation
and each cell has exactly five additional workspace positions.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A fresh program and a collection of designated result addresses. -/
structure PhaseFreshBlock (n : ℕ) (A : ℕ → Type) where
  size : ℕ
  program : PhaseFreshProgram n size
  outputs : A size

/-- Lifts older wire addresses into the register after an addressed block. -/
def PhaseFreshBlock.lift {n : ℕ} {A : ℕ → Type} (p : PhaseFreshBlock n A) (i : Fin n) : Fin p.size :=
  i.castLE p.program.bound

/-- Reading any lifted old wire after execution gives its input bit. -/
theorem phase_fresh_block_lift_value {n : ℕ} {A : ℕ → Type}
    (p : PhaseFreshBlock n A) (x : Reg n) (i : Fin n) :
    p.program.run x (p.lift i) = x i := phase_fresh_old_value p.program x i

/-- Whole word views also survive lifting through the block. -/
theorem phase_fresh_read_lift {n : ℕ} {A : ℕ → Type}
    (p : PhaseFreshBlock n A) (x : Reg n) (ws : List (Fin n)) :
    phaseReadWires (p.program.run x) (ws.map p.lift) = phaseReadWires x ws := by
  unfold phaseReadWires
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact phase_fresh_block_lift_value p x i

/-- Both outputs of a full adder, at the second and fifth fresh addresses. -/
def phaseFreshAdderCell {n : ℕ} (a b c : Fin n) : PhaseFreshBlock n (fun m => Fin m × Fin m) :=
  let p₁ := (PhaseFreshProgram.empty n).push (.binary .xor a b)
  let p₂ := p₁.push (.binary .xor (Fin.last n) c.castSucc)
  let p₃ := p₂.push (.binary .and a.castSucc.castSucc b.castSucc.castSucc)
  let p₄ := p₃.push (.binary .and (Fin.last n).castSucc.castSucc c.castSucc.castSucc.castSucc)
  let p₅ := p₄.push (.binary .or (Fin.last (n+2)).castSucc (Fin.last (n+3)))
  ⟨n+5, p₅, ((Fin.last (n+1)).castSucc.castSucc.castSucc, Fin.last (n+4))⟩

/-- The two physical result addresses have exactly the full-adder values. -/
theorem phase_fresh_adder_cell_eval {n : ℕ} (a b c : Fin n) (x : Reg n) :
    let p := phaseFreshAdderCell a b c
    ((p.program.run x) p.outputs.1, (p.program.run x) p.outputs.2) =
      binomialFullAdder (x a) (x b) (x c) := by
  simp only [phaseFreshAdderCell, PhaseFreshProgram.run, Fin.snoc_last, Fin.snoc_castSucc,
    PhaseFreshGate.eval, PhaseBoolBinary.eval, binomialFullAdder]

/-- The five-gate comparison cell, with its updated carry at the last wire. -/
def phaseFreshCompareCell {n : ℕ} (a b c : Fin n) : PhaseFreshBlock n Fin :=
  let p₁ := (PhaseFreshProgram.empty n).push (.unary true a)
  let p₂ := p₁.push (.binary .and (Fin.last n) b.castSucc)
  let p₃ := p₂.push (.binary .or (Fin.last n).castSucc b.castSucc.castSucc)
  let p₄ := p₃.push (.binary .and (Fin.last (n+2)) c.castSucc.castSucc.castSucc)
  let p₅ := p₄.push (.binary .or (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3)))
  ⟨n+5, p₅, Fin.last (n+4)⟩

/-- The addressed comparison cell implements the locked carry operation. -/
theorem phase_fresh_compare_cell_eval {n : ℕ} (a b c : Fin n) (x : Reg n) :
    let p := phaseFreshCompareCell a b c
    (p.program.run x) p.outputs = binomialCompareCarry (x a) (x b) (x c) := by
  simp only [phaseFreshCompareCell, PhaseFreshProgram.run, Fin.snoc_last, Fin.snoc_castSucc,
    PhaseFreshGate.eval, PhaseBoolBinary.eval, Bool.true_xor, binomialCompareCarry]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
