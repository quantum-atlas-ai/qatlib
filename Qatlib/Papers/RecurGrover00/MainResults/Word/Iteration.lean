/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Preparation

@[expose] public section

/-!
# Explicit diffusion from the supplied unitary in Eqs. (2.2)–(2.4)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Word

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary

variable {I M L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]

/-- The signed reflection adds only the designated basis component to minus the input. -/
theorem zero_action (s : I) (β : ℝ) (v : QState I) :
    ApplyGate (zeroPhase s β) v = ((1 - phase β) * v s) • Ket s - v := by
  rw [zeroPhase, applyGate_diagonal]
  funext i
  by_cases h : i = s
  · subst i
    simp [Ket]
    ring
  · simp [h,Ket]

/-- The rotation in Eq. (2.2) is implemented by the inverse preparation,
the signed reference gate and the preparation, in this order. -/
theorem diffusion (A : Matrix (StateIndex M L) (StateIndex M L) ℂ)
    (hA : A ∈ unitaryGroup _ ℂ) (s : StateIndex M L) (β : ℝ)
    (v : QState (StateIndex M L)) :
    ApplyGate A (ApplyGate (zeroPhase s β) (ApplyGate Aᴴ v)) =
      GApply β (ApplyGate A (Ket s)) v := by
  have hh : ApplyGate A (ApplyGate Aᴴ v) = v := by
    rw [← applyGate_mul, show A * Aᴴ = 1 by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hA, applyGate_one]
  have hs : ApplyGate Aᴴ v s = ∑ i, star (ApplyGate A (Ket s) i) * v i := by
    simp only [column]
    simp only [ApplyGate, Matrix.mulVec, dotProduct, conjTranspose_apply]
  rw [zero_action, ApplyGate, Matrix.mulVec_sub, Matrix.mulVec_smul]
  change _ • ApplyGate A (Ket s) - ApplyGate A (ApplyGate Aᴴ v) = _
  rw [hh, hs]
  funext i
  simp only [GApply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, phase]
  ring

/-- One marked phase followed by three oracle-independent matrix gates. -/
def iteration (A : Matrix I I ℂ) (s : I) (β : ℝ) : Circuit I :=
  [Step.query, Step.gate Aᴴ, Step.gate (zeroPhase s β), Step.gate A]

/-- The legal word realizes exactly the generalized recurrence on arbitrary amplitudes. -/
theorem one (A : Matrix (StateIndex M L) (StateIndex M L) ℂ)
    (hA : A ∈ unitaryGroup _ ℂ) (s : StateIndex M L) (β γ : ℝ)
    (v : QState (StateIndex M L)) :
    Run (generalizedPhaseQuery γ) (iteration A s β) v =
      groverStep β γ (ApplyGate A (Ket s)) v := by
  simp only [iteration, run_query, run_gate, run_nil, diffusion A hA, groverStep]
  have he : ApplyGate (generalizedPhaseQuery γ) v = phaseMarked γ v := by
    rw [generalizedPhaseQuery, applyGate_diagonal]
    funext i
    cases i <;> simp [phaseMarked]
  rw [he]

end Qatlib.Papers.RecurGrover00.MainResults.Word
