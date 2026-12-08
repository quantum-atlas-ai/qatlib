/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseCleanCompile

@[expose] public section

/-!
# Source-basis word for the new dyadic numerator bit

[Kitaev1995], Lemma 10. Given an octant label, the two leading bits of
the previous numerator, and a flag for its lower bits, two borrow stages
compute the one new numerator bit. The word implements these stages
in the source `Q` basis with clean workspace.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Borrow out when subtracting two bits from an input bit whose
complement is `c`. -/
def phaseDyadicBorrow (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

/-- Computes bit two of `octant + 2 - leading - lowerNonzero`, with
little-endian octant and leading pairs. The two leading bits are taken
from the previous numerator's highest two positions. -/
def phaseDyadicHighBit (s₀ s₁ s₂ t₀ t₁ nz : Bool) : Bool :=
  (s₂ ^^ s₁) ^^ phaseDyadicBorrow t₁ (phaseDyadicBorrow t₀ nz (!s₀)) s₁

/-- Signed Euclidean division gives the same high bit as the two borrow stages. -/
theorem phase_dyadic_high_bit_value (s₀ s₁ s₂ t₀ t₁ nz : Bool) :
    (phaseDyadicHighBit s₀ s₁ s₂ t₀ t₁ nz).toNat =
      ((((s₀.toNat : ℤ)+2*(s₁.toNat : ℤ)+4*(s₂.toNat : ℤ)+2-
        ((t₀.toNat : ℤ)+2*(t₁.toNat : ℤ))-(nz.toNat : ℤ))/4)%2).toNat := by
  cases s₀ <;> cases s₁ <;> cases s₂ <;> cases t₀ <;> cases t₁ <;> cases nz <;> decide

/-- The low-to-high octant bits occupy wires 0–2, the low-to-high
leading pair occupies wires 3–4, and wire 5 is the lower-nonzero flag.
Wires 6–16 hold the Boolean arithmetic intermediate values. -/
def phaseDyadicHighProgram : List (PhaseBoolInstruction 18) :=
  [.unary true 0 6 (by decide),
    .binary .or 3 5 7 (by decide) (by decide),
    .binary .and 3 5 8 (by decide) (by decide),
    .binary .and 6 7 9 (by decide) (by decide),
    .binary .or 8 9 10 (by decide) (by decide),
    .binary .or 4 10 11 (by decide) (by decide),
    .binary .and 4 10 12 (by decide) (by decide),
    .binary .and 1 11 13 (by decide) (by decide),
    .binary .or 12 13 14 (by decide) (by decide),
    .binary .xor 2 1 15 (by decide) (by decide),
    .binary .xor 15 14 16 (by decide) (by decide)]

/-- The last intermediate bit is copied to the separate output wire 17. -/
def phaseDyadicHighLayout : PhaseOutputLayout 18 1 where
  read := fun _ => 16
  out := ⟨fun _ => 17, fun i j _ => Subsingleton.elim i j⟩
  separate := fun _ _ => by
    change (16 : Fin 18) ≠ 17
    decide

/-- The actual addressed matrix word, including output copy and cleanup. -/
noncomputable def phaseDyadicHighCircuit : Circuit (Reg 18) :=
  phaseCleanCircuit phaseDyadicHighProgram phaseDyadicHighLayout

/-- The addressed Boolean assignments implement the two borrow stages. -/
theorem phase_dyadic_high_program_value (x : Reg 18) :
    phaseEvalBoolean phaseDyadicHighProgram x 16 =
      phaseDyadicHighBit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp (disch := decide) only [phaseDyadicHighProgram, phaseEvalBoolean, PhaseBoolInstruction.target,
    PhaseBoolInstruction.value, PhaseBoolBinary.eval, Function.update_self, Function.update_of_ne,
    Bool.true_xor, phaseDyadicHighBit, phaseDyadicBorrow]

/-- The source word uses exactly 45 gates, is unitary, and calls no oracle. -/
theorem phase_dyadic_high_circuit_resources :
    IsUnitaryCircuit phaseDyadicHighCircuit ∧ GateCount phaseDyadicHighCircuit = 45 ∧
      QueryCount phaseDyadicHighCircuit = 0 := by
  obtain ⟨hu, hq, hg, _⟩ := phase_clean_circuit_resources phaseDyadicHighProgram phaseDyadicHighLayout
  have hlen : (phaseLowerBoolean phaseDyadicHighProgram).length = 22 := by decide
  rw [hlen] at hg
  exact ⟨hu, hg, hq⟩

/-- With zero workspace, the source word XORs the high numerator bit
into wire 17 and restores each input and workspace wire. -/
theorem phase_dyadic_high_circuit_on_ket (x : Reg 18)
    (hzero : ∀ t : Fin 18, 6 ≤ t.val → t.val < 17 → x t = false) :
    Run (1 : Matrix (Reg 18) (Reg 18) ℂ) phaseDyadicHighCircuit (Ket x) =
      Ket (Function.update x 17 (x 17 ^^ phaseDyadicHighBit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) := by
  have hfresh : (phaseDyadicHighProgram.map PhaseBoolInstruction.target).Nodup := by decide
  have hwork : ∀ g ∈ phaseDyadicHighProgram, 6 ≤ g.target.val ∧ g.target.val < 17 := by decide
  have hdisjoint : ∀ g ∈ phaseDyadicHighProgram,
      (∀ j, g.target ≠ phaseDyadicHighLayout.out j) ∧
        ∀ i ∈ g.controls, ∀ j, i ≠ phaseDyadicHighLayout.out j := by decide
  obtain ⟨hrun, hout, hbit⟩ := phase_clean_circuit_on_ket phaseDyadicHighProgram phaseDyadicHighLayout x hfresh
    (fun g hg => let h := hwork g hg; hzero _ h.1 h.2) hdisjoint
  rw [phaseDyadicHighCircuit, hrun]
  congr 1
  funext i
  by_cases hi : i = 17
  · subst i
    rw [Function.update_self]
    have h := hbit 0
    change _ = (x 17 ^^ phaseEvalBoolean phaseDyadicHighProgram x 16) at h
    rwa [phase_dyadic_high_program_value] at h
  · rw [Function.update_of_ne hi]
    exact hout i (fun _ => hi)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
