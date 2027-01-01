/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Locality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cutoff-independent creation and annihilation on the number core
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The raising matrix is the adjoint of the original cutoff lowering. -/
def raising (D : ℕ) : Op D := (oscillatorLowering D)ᴴ

/-- A lifted finite matrix at a retained coordinate is a row sum
against the original state coordinates. -/
theorem row_action {D : ℕ} (X : Op D) (v : State) {i : ℕ} (hi : i < D) :
    lift X v i = ∑ j : Fin D, X ⟨i,hi⟩ j * v j.val := by
  rw [lift_eq]
  exact pad_apply D _ ⟨i,hi⟩

/-- Exact coordinate action of the truncated lowering operator. -/
theorem lower_value (D : ℕ) (v : State) (i : ℕ) :
    lift (oscillatorLowering D) v i =
      if i+1 < D then (Real.sqrt (i+1) : ℂ) * v (i+1) else 0 := by
  by_cases hi : i < D
  · rw [row_action _ _ hi]
    by_cases hj : i+1 < D
    · let j : Fin D := ⟨i+1,hj⟩
      rw [ite_eq_left hj,Finset.sum_eq_single j]
      · simp [oscillatorLowering,j]
      · intro a _ ha
        have hx : a.val ≠ i+1 := fun e => ha (Fin.ext e)
        simp [oscillatorLowering,hx]
      simp
    rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun a _ => by
      have hx : a.val ≠ i+1 := by omega
      simp [oscillatorLowering,hx]
  rw [lift_eq,pad_low _ _ i (by omega),ite_eq_right (by omega)]

/-- The raising operator has zero output at the vacuum. -/
theorem raise_zero (D : ℕ) (v : State) : lift (raising D) v 0 = 0 := by
  by_cases hi : 0 < D
  · rw [row_action _ _ hi]
    simp [raising,oscillatorLowering,Matrix.conjTranspose_apply]
  rw [lift_eq,pad_low _ _ 0 (by omega)]

/-- Exact raising amplitudes up to the retained top level. -/
theorem raise_value (D : ℕ) (v : State) (i : ℕ) :
    lift (raising D) v (i+1) =
      if i+1 < D then (Real.sqrt (i+1) : ℂ) * v i else 0 := by
  by_cases hi : i+1 < D
  · let j : Fin D := ⟨i,by omega⟩
    rw [row_action _ _ hi,ite_eq_left hi,Finset.sum_eq_single j]
    · simp [raising,oscillatorLowering,Matrix.conjTranspose_apply,j]
    · intro a _ ha
      have hx : i ≠ a.val := fun e => ha (Fin.ext e.symm)
      simp [raising,oscillatorLowering,Matrix.conjTranspose_apply,hx]
    simp
  rw [lift_eq,pad_low _ _ _ (by omega),ite_eq_right hi]

/-- One extra level suffices for every lowering action on the core. -/
theorem local_lower : Local 1 oscillatorLowering := by
  intro m v hv
  refine ⟨_,pad_low (m+1) (onState (cut (m+1) v) (oscillatorLowering _)),?_⟩
  intro D hd
  change lift _ v = lift (oscillatorLowering (m+1)) v
  ext i
  rw [lower_value,lower_value]
  by_cases hi : i+1 < m+1
  · rw [ite_eq_left hi,ite_eq_left (by omega)]
  simp [hv _ (show m ≤ i+1 by omega)]

/-- One extra level is sufficient for every raising action on the core. -/
theorem local_raise : Local 1 raising := by
  intro m v hv
  refine ⟨_,pad_low (m+1) (onState (cut (m+1) v) (raising _)),?_⟩
  intro D hd
  change lift _ v = lift (raising (m+1)) v
  ext i
  cases i with
  | zero => rw [raise_zero,raise_zero]
  | succ i =>
    rw [raise_value,raise_value]
    by_cases hi : i+1 < m+1
    · rw [ite_eq_left hi,ite_eq_left (by omega)]
    simp [hv i (by omega)]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
