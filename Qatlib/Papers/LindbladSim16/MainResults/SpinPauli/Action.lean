/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.State

@[expose] public section

/-!
# Action of one Pauli word on a spin coherence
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

theorem coordinate (u : Bool) (s x : Reg n) (b : Bool) (y : Finset (Sites n)) :
    word (axis u s) (basis _ y) (basis _ (state x b)) =
      if y = state x (changeSpin u b) then spinSign u b * phase s x else 0 := by
  rw [entry,Fintype.prod_option,spin,spin_entry]
  simp only [address,bit_entry]
  by_cases he : y = state x (changeSpin u b)
  · subst y
    simp only [spin,address,ite_true,phase]
  rw [ite_eq_right he]
  by_cases hs : decide (none ∈ y) = changeSpin u b
  · have hn : ¬ ∀ i, decide (some i ∈ y) = x i := fun h => he (same x _ hs h)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]
  · rw [ite_eq_right hs,zero_mul]

theorem action (u : Bool) (s x : Reg n) (b : Bool) :
    word (axis u s)*probe (state x b) =
      (spinSign u b * phase s x) • probe (state x (changeSpin u b)) := by
  ext i j
  obtain ⟨y,rfl⟩ := (basis _).surjective i
  by_cases hj : j = basis _ ∅
  · subst j
    rw [probe,Matrix.mul_single_apply_same,coordinate,mul_one]
    by_cases h : y = state x (changeSpin u b)
    · subst y
      simp [probe]
    · simp [probe,h,Ne.symm h]
  · rw [probe,Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
    simp [probe,Ne.symm hj]

/-- On the all-zero column every Z address mask contributes one. -/
theorem blank (u : Bool) (s : Reg n) :
    word (axis u s) * probe (∅ : Finset (Sites n)) =
      probe (state (fun _ : Fin n => false) (changeSpin u false)) := by
  rw [←inactive,action]
  cases u <;> simp [phase,polarity,spinSign]

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
