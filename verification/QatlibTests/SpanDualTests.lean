/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SpanProgReich09.MainResults.DualWitness
public import Qatlib.Papers.SpanProgReich09.MainResults.LegacyCosts

@[expose] public section


/-! # Nonempty acceptance/rejection and degenerate span-program regressions -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Classical ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SpanProgReich09.MainResults
open Qatlib.Papers.SpanProgReich09.MainResults

namespace QatlibTests.SpanDualTests

/-- A one-bit span program with one vector available exactly on the true input. -/
def bitProgram : SpanProgram 1 where
  dim := 1
  idx := 1
  target := fun _ => 1
  vec := fun _ _ => 1
  label := fun _ => some (0, true)

/-- The false input has no available vector and is actually rejected. -/
theorem bitReject : bitProgram.fP (fun _ => false) = false := by
  have hn : ¬ ∃ w, bitProgram.combo (fun _ => false) w = bitProgram.target := by
    rintro ⟨w, hw⟩
    have h := congrFun hw (show Fin bitProgram.dim from ⟨0, by decide⟩)
    simp [bitProgram, SpanProgram.combo, SpanProgram.piCoeff,
      SpanProgram.Available, SpanProgram.IsFree] at h
  simp [SpanProgram.fP, hn]

/-- The true input has an explicit available-vector combination and is accepted. -/
theorem bitAccept : bitProgram.fP (fun _ => true) = true := by
  have hex : ∃ w, bitProgram.combo (fun _ => true) w = bitProgram.target := by
    refine ⟨fun _ => 1, ?_⟩
    ext r
    simp [bitProgram, SpanProgram.combo, SpanProgram.piCoeff,
      SpanProgram.Available, SpanProgram.IsFree]
    change Finset.card (Finset.univ : Finset (Fin 1)) = 1
    decide
  simp [SpanProgram.fP, hex]

/-- The existential theorem produces a nonzero rejection witness on a real input. -/
theorem rejectWitness : ∃ w' : Fin bitProgram.dim → ℂ,
    Inner bitProgram.target w' ≠ 0 ∧
      ∀ i, bitProgram.Available (fun _ => false) i → bitProgram.dualCoord w' i = 0 :=
  dualWitness bitProgram (fun _ => false) bitReject

/-- The converse rules out a spurious dual witness on an accepted input. -/
theorem acceptNoDual : ¬ ∃ w' : Fin bitProgram.dim → ℂ,
    Inner bitProgram.target w' ≠ 0 ∧
      ∀ i, bitProgram.Available (fun _ => true) i → bitProgram.dualCoord w' i = 0 := by
  rintro ⟨w', ht, hav⟩
  have h := dualConverse bitProgram (fun _ => true) w' ht hav
  rw [bitAccept] at h
  cases h

/-- Even with no available input vectors the target zero is accepted. -/
def zeroProgram : SpanProgram 0 where
  dim := 0
  idx := 0
  target := 0
  vec := fun i => Fin.elim0 i
  label := fun i => Fin.elim0 i

/-- The zero-dimensional target has a genuine zero combination. -/
theorem zeroAccept : zeroProgram.fP (fun i => Fin.elim0 i) = true := by
  have hex : ∃ w, zeroProgram.combo (fun i => Fin.elim0 i) w = zeroProgram.target := by
    refine ⟨0, ?_⟩
    ext r
    exact Fin.elim0 r
  simp [SpanProgram.fP, hex]

/-- No rejection witness is manufactured in dimension zero. -/
theorem zeroNoDual : ¬ ∃ w' : Fin zeroProgram.dim → ℂ,
    Inner zeroProgram.target w' ≠ 0 ∧
      ∀ i, zeroProgram.Available (fun j => Fin.elim0 j) i → zeroProgram.dualCoord w' i = 0 := by
  rintro ⟨w', ht, hav⟩
  have h := dualConverse zeroProgram (fun i => Fin.elim0 i) w' ht hav
  rw [zeroAccept] at h
  cases h

/-- The legacy cost defect already occurs on a nonempty single-input domain
whose zero-bit encoding is injective, so it does not depend on an empty domain. -/
theorem singletonCost :
    Function.Injective (fun (_ : Fin 1) (j : Fin 0) => (Fin.elim0 j : Bool)) ∧
      ¬ oldUpper (fun (_ : Fin 1) (j : Fin 0) => (Fin.elim0 j : Bool))
        (fun _ => (0 : Fin 1)) ⊤ := by
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · exact topCostFalse _ _

end QatlibTests.SpanDualTests
