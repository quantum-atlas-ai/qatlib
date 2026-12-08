/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseCleanCompile

@[expose] public section

/-!
# Updating the lower-nonzero flag of a dyadic numerator

[Kitaev1995], Lemma 10. With one bit appended to the high end, exactly
one old leading bit joins the low block. The source gate word computes
an OR to update the lower-nonzero flag, using a clean work wire.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The OR of the newly included bit and former flag is evaluated in wire 2. -/
def phaseDyadicFlagProgram : List (PhaseBoolInstruction 4) :=
  [.binary .or 0 1 2 (by decide) (by decide)]

/-- Wire 3 receives the result of the flag update. -/
def phaseDyadicFlagLayout : PhaseOutputLayout 4 1 where
  read := fun _ => 2
  out := ⟨fun _ => 3, fun i j _ => Subsingleton.elim i j⟩
  separate := fun _ _ => by change (2 : Fin 4) ≠ 3; decide

/-- The source-basis flag update with output copy and uncomputation. -/
noncomputable def phaseDyadicFlagCircuit : Circuit (Reg 4) :=
  phaseCleanCircuit phaseDyadicFlagProgram phaseDyadicFlagLayout

/-- The flag update uses seven addressed gates, all unitary, and no queries. -/
theorem phase_dyadic_flag_circuit_resources :
    IsUnitaryCircuit phaseDyadicFlagCircuit ∧ GateCount phaseDyadicFlagCircuit = 7 ∧
      QueryCount phaseDyadicFlagCircuit = 0 := by
  obtain ⟨hu, hq, hg, _⟩ := phase_clean_circuit_resources phaseDyadicFlagProgram phaseDyadicFlagLayout
  have hlen : (phaseLowerBoolean phaseDyadicFlagProgram).length = 3 := by decide
  rw [hlen] at hg
  exact ⟨hu, hg, hq⟩

/-- The update XORs the OR into the separate output and restores the
work bit. Inputs 0 and 1 remain available for subsequent operations. -/
theorem phase_dyadic_flag_circuit_on_ket (x : Reg 4) (hzero : x 2 = false) :
    Run (1 : Matrix (Reg 4) (Reg 4) ℂ) phaseDyadicFlagCircuit (Ket x) =
      Ket (Function.update x 3 (x 3 ^^ (x 0 || x 1))) := by
  have hfresh : (phaseDyadicFlagProgram.map PhaseBoolInstruction.target).Nodup := by decide
  have hwork : ∀ g ∈ phaseDyadicFlagProgram, g.target = 2 := by decide
  have hdisjoint : ∀ g ∈ phaseDyadicFlagProgram,
      (∀ j, g.target ≠ phaseDyadicFlagLayout.out j) ∧
        ∀ i ∈ g.controls, ∀ j, i ≠ phaseDyadicFlagLayout.out j := by decide
  obtain ⟨hrun, hout, hbit⟩ := phase_clean_circuit_on_ket phaseDyadicFlagProgram phaseDyadicFlagLayout x hfresh
    (fun g hg => (hwork g hg).symm ▸ hzero) hdisjoint
  rw [phaseDyadicFlagCircuit, hrun]
  congr 1
  funext i
  by_cases hi : i = 3
  · subst i
    rw [Function.update_self]
    have h := hbit 0
    change _ = (x 3 ^^ phaseEvalBoolean phaseDyadicFlagProgram x 2) at h
    norm_num [phaseDyadicFlagProgram, phaseEvalBoolean, PhaseBoolInstruction.target,
      PhaseBoolInstruction.value, PhaseBoolBinary.eval] at h
    exact h
  · rw [Function.update_of_ne hi]
    exact hout i (fun _ => hi)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
