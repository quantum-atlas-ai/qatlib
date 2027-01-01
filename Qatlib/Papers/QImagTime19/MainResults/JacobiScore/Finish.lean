/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiScore.Transfer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compute a locally certified unitary with a complete final arithmetic count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiScore

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry)
open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration (Frame Represents)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I]
  {i j : I} {X Y : Matrix I I ℂ} {F : Frame I} {η : ℝ}

/-- Evaluate two dense products on the chosen original basis, with
one conjugate transpose. -/
def compose (L R P : Matrix.unitaryGroup I ℂ) :=
  (JacobiIteration.adjoint R.val).bind fun D =>
    (AssembleFit.product D P.val).bind fun A => AssembleFit.product A L.val

theorem compose_value (L R P : Matrix.unitaryGroup I ℂ) :
    (compose L R P).value = (star R * P * L).val := by
  simp only [compose,Run.bind,JacobiIteration.adjoint,AssembleFit.product_value]
  rfl

theorem compose_work (L R P : Matrix.unitaryGroup I ℂ) :
    (compose L R P).work = Fintype.card I ^ 2 + 16*Fintype.card I ^ 3 := by
  simp only [compose,Run.bind,JacobiIteration.adjoint,AssembleFit.product_work]
  ring

/-- Apply the computed phase correction and both basis changes. -/
def finish (F : Frame I) : Run (Matrix.unitaryGroup I ℂ) :=
  (correct F.current).bind fun P =>
    let t := compose F.left F.right P
    ⟨⟨t.value,by
      rw [show t.value = _ from compose_value _ _ _]
      exact (star F.right * P * F.left).property⟩,t.work⟩

theorem finish_work (F : Frame I) :
    (finish F).work ≤ Fintype.card I * 8 + (Fintype.card I ^ 2 + 16*Fintype.card I ^ 3) := by
  simp only [finish,Run.bind,compose_work]
  exact Nat.add_le_add_right (correct_cost _) _

theorem finish_score (hf : Represents X F)
    (h : (Fintype.card I:ℝ)^2 * Real.sqrt (error F.current) ≤ η) :
    Near X (finish F).value η := by
  have he : (finish F).value = star F.right * (correct F.current).value * F.left := by
    apply Subtype.ext
    exact compose_value _ _ _
  rw [he]
  exact restore hf _ (near h)

end Qatlib.Papers.QImagTime19.MainResults.JacobiScore
