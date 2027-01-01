/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiIteration.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# One costed Jacobi update and its contraction estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiIteration

open Matrix
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry scan pairs embed block)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {D : ℕ}

/-- A diagonal choice makes no change. It can win the scan only when
every off-diagonal entry already vanishes. -/
def move (F : Frame I) (u : I × I) : Run (Frame I) :=
  if h : u.1 = u.2 then ⟨F,0⟩
  else (JacobiBlock.pivot (block F.current u.1 u.2)).bind fun p => rotate h F p.1 p.2

theorem move_work (F : Frame I) (u : I × I) :
    (move F u).work ≤ 198 + (112 * Fintype.card I + 2 * Fintype.card I ^ 2) := by
  rw [move]
  split
  · exact Nat.zero_le _
  · rw [Run.bind,rotate_work]
    exact Nat.add_le_add_right (JacobiBlock.pivot_work _) _

theorem move_preserves {X : Matrix I I ℂ} {F : Frame I}
    (hf : Represents X F) (u : I × I) : Represents X (move F u).value := by
  rw [move]
  split
  · exact hf
  next h =>
    simp only [Run.bind]
    let p := (JacobiBlock.pivot (block F.current u.1 u.2)).value
    exact preserve h p.1 p.2 hf

theorem move_decrease (F : Frame I) (u : I × I) :
    error (move F u).value.current + entry F.current u.1 u.2 ≤ error F.current := by
  rw [move]
  split
  next h => simp [entry,h]
  next h =>
    rw [Run.bind,rotate_value]
    exact JacobiEnergy.decrease h F.current

/-- Scan and then execute a pivot on the largest pair. -/
def advance (e : I ≃ Fin D) (x : I) (F : Frame I) :=
  (scan F.current (pairs e) (x,x)).bind (move F)

theorem advance_work (e : I ≃ Fin D) (x : I) (F : Frame I) :
    (advance e x F).work ≤ 320*D^2 := by
  have hc := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hd : 1 ≤ D := lt_of_le_of_lt (Nat.zero_le _) (e x).isLt
  rw [advance,Run.bind,JacobiEnergy.scan_work,JacobiEnergy.pairs_length]
  refine (Nat.add_le_add_left (move_work _ _) _).trans ?_
  rw [hc]
  nlinarith only [hd,Nat.mul_le_mul_left D hd]

theorem contract (e : I ≃ Fin D) (x : I) (F : Frame I) :
    (D:ℝ)^2 * error (advance e x F).value.current + error F.current ≤
      (D:ℝ)^2 * error F.current := by
  let u := (scan F.current (pairs e) (x,x)).value
  have hu := mul_le_mul_of_nonneg_left (move_decrease F u) (sq_nonneg (D:ℝ))
  rw [advance,Run.bind]
  unfold u at hu
  linarith only [hu,JacobiEnergy.pivot_size e F.current x]

end Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
