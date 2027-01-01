/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Average
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pulling one measured spin through the mixer

Keep the action on an arbitrary ket so the two endpoint formulas
can be composed before averaging over the preparation phases.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


private theorem flip_action (u : V) (y : (V → Bool) → ℂ) (x : V → Bool) :
    (bitX u *ᵥ y) x = y (toggle u x) := by
  simp [bitX,mulVec,dotProduct]

private theorem turn (u : V) (β : ℝ) (y : (V → Bool) → ℂ) (x : V → Bool) :
    (evolve β (bitX u) *ᵥ y) x = (Real.cos β : ℂ) * y x -
      Complex.I * Real.sin β * y (toggle u x) := by
  rw [evolve,Qatlib.Foundations.MatrixAlgebra.CliffordWalk.exp_euler _ (bitX_sq _) _,
    Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,flip_action,
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

private theorem adjoint_turn (u : V) (β : ℝ) :
    (evolve β (bitX u))ᴴ = evolve (-β) (bitX u) := by
  simp [evolve,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,bitX_hermitian]

omit [Fintype V] in
private theorem spin_flip (u : V) (x : V → Bool) :
    Hyper.spin (toggle u x u) = -Hyper.spin (x u) := by
  simp only [toggle,Function.update_self]
  cases x u <;> simp [Hyper.spin]

/-- The exact full-register Heisenberg update of one Z readout. -/
theorem spin_action (u : V) (β : ℝ) (y : (V → Bool) → ℂ) (x : V → Bool) :
    (pull (evolve β (mixer V)) (bitZ u) *ᵥ y) x =
      (Hyper.spin (x u) : ℂ) * ((Real.cos (2*β) : ℂ) * y x -
        Complex.I * Real.sin (2*β) * y (toggle u x)) := by
  rw [mix_trim β (ActsOn.on_z (Finset.mem_singleton_self u)),mixAt,Finset.sum_singleton,
    pull,adjoint_turn,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,turn,bitZ,
    Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,spin_flip,turn,turn,toggle_twice,
    Real.cos_neg,Real.sin_neg,Real.cos_two_mul',Real.sin_two_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
