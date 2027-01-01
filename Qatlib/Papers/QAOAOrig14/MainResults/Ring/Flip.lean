/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Model

@[expose] public section

/-!
# Covariance of the circuit under bit flips

Changing computational basis labels by a fixed mask preserves
the uniform state and all X rotations. Applying the mask to the
cost and to the observable thus preserves the measured expectation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {V : Type} (mask : V → Bool)

/-- Complement every bit selected by a fixed mask. -/
def flip : Equiv.Perm (V → Bool) where
  toFun x v := if mask v then !(x v) else x v
  invFun x v := if mask v then !(x v) else x v
  left_inv x := by funext v; cases h : mask v <;> simp [h]
  right_inv x := by funext v; cases h : mask v <;> simp [h]

variable [Fintype V] [DecidableEq V] (C : (V → Bool) → ℝ) {p : ℕ}

/-- Covariance of the actual matrix of one cost-mixer pair. -/
theorem flip_step (β γ : ℝ) (x y : V → Bool) :
    step β γ (C ∘ flip mask) x y = step β γ C (flip mask x) (flip mask y) := by
  rw [step_entry,step_entry,Function.comp_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [flip,Equiv.coe_fn_mk]
  cases mask v <;> simp [q]

/-- The same relabeling holds at every depth. -/
theorem flip_circuit (β γ : Fin p → ℝ) (x y : V → Bool) :
    circuit p β γ (C ∘ flip mask) x y =
      circuit p β γ C (flip mask x) (flip mask y) := by
  induction p generalizing x y with
  | zero => simp [circuit,Matrix.one_apply]
  | succ p ih =>
    rw [circuit,circuit,Matrix.mul_apply,Matrix.mul_apply]
    exact Fintype.sum_equiv (flip mask) _ _ fun z => by rw [ih,flip_step]

/-- The initial plus state is invariant under the mask. -/
theorem flip_state (β γ : Fin p → ℝ) (x : V → Bool) :
    state β γ (C ∘ flip mask) x = state β γ C (flip mask x) := by
  rw [state,state,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  exact Fintype.sum_equiv (flip mask) _ _ fun z => by rw [flip_circuit]; rfl

/-- Real Born expectation for a cost and a possibly different observable. -/
def observe (β γ : Fin p → ℝ) (A : (V → Bool) → ℝ) : ℝ :=
  ∑ x, probability β γ C x * A x

/-- Simultaneously relabeling cost and readout preserves the measured value. -/
theorem flip_observe (β γ : Fin p → ℝ) (A : (V → Bool) → ℝ) :
    observe (C ∘ flip mask) β γ (A ∘ flip mask) = observe C β γ A := by
  exact Fintype.sum_equiv (flip mask) _ _ fun x => by
    rw [probability,flip_state,Function.comp_apply,probability]

/-- A physical edge score can be computed from its spin-pair mean. -/
theorem observe_cut (β γ : Fin p → ℝ) (e : Sym2 V) :
    observe C β γ (fun x => (1 - parity x e)/2) =
      (1 - observe C β γ (fun x => parity x e))/2 := by
  simp only [observe,← mul_div_assoc,mul_sub,mul_one,← Finset.sum_div,
    Finset.sum_sub_distrib,probability_total]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
