/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Pauli
public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Cubes

@[expose] public section

/-!
# Named tensor products in the Pauli input format
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

theorem identity_letter : Native.letter 0 = 1 := by
  ext x y
  cases x <;> cases y <;> rfl

theorem flip_letter : Native.letter 1 = PauliX := by
  ext x y
  cases x <;> cases y <;> rfl

theorem sign_letter : Native.letter 3 = PauliZ := by
  ext x y
  cases x <;> cases y <;> rfl

open Qatlib.Foundations.PureStateMath.QubitPauli in
theorem letter_adjoint (k : Fin 4) : (Native.letter k)ᴴ = Native.letter k := by
  have h : (pauliMatrix k)ᴴ = pauliMatrix k := by fin_cases k <;> simp [pauliMatrix]
  ext x y
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (boolEquivFin2 x) (boolEquivFin2 y)) h

/-- A Pauli word in the same wire ordering as the data register. -/
def code (s : W → Fin 4) := fun i => s ((Fintype.equivFin W).symm i)

def word (s : W → Fin 4) := Native.string (data W) (fun i => Native.letter (code s i))

theorem word_unitary (s : W → Fin 4) : word s ∈ Matrix.unitaryGroup _ ℂ :=
  Native.string_unitary _ _ (fun _ => Native.letter_unitary _)

theorem word_adjoint (s : W → Fin 4) : (word s)ᴴ = word s := by
  simp only [word,Native.string_adjoint,letter_adjoint]

theorem entry (s : W → Fin 4) (x y : Finset W) :
    word s (basis W x) (basis W y) =
      ∏ i, Native.letter (s i) (decide (i ∈ x)) (decide (i ∈ y)) := by
  rw [word,Native.string,← (Fintype.equivFin W).symm.prod_comp
    (fun i => Native.letter (s i) (decide (i ∈ x)) (decide (i ∈ y)))]
  simp only [code,data,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
