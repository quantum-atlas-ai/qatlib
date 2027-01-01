/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Reversal
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact list inversion and unchanged walk charges

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : H ≃ₗᵢ[ℂ] H) (e : H) (P : H →L[ℂ] H) {r : ℝ}

/-- All six instructions cancel with their indicated inverses. -/
theorem undo_step (he : ‖e‖ = 1) (hp : ∀ v, P (P v) = P v) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (k : Fin 6) (v : H × H) :
    ExactAmplification.step A e P r (opposite k) (ExactAmplification.step A e P r k v) = v := by
  let c : ℂ := Real.sqrt (1-r)
  let s : ℂ := Real.sqrt r
  have hc : c^2+s^2 = 1 := by
    unfold c s
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),
      Real.sq_sqrt hr,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one]
  fin_cases k
  · exact Prod.ext (A.symm_apply_apply _) (A.symm_apply_apply _)
  · exact Prod.ext (A.apply_symm_apply _) (A.apply_symm_apply _)
  · exact undo_rotation c s hc v
  · have hu := undo_rotation c (-s) (by rw [neg_sq,hc]) v
    rw [neg_neg,neg_smul,neg_smul,sub_neg_eq_add,← sub_eq_add_neg] at hu
    exact hu
  · exact Prod.ext (seed_twice e he v.1) (neg_neg _)
  · exact Prod.ext rfl (phase_twice P hp v.2)

/-- Reverse order with the inverse label in each position. -/
def backward (L : List (Fin 6)) := L.reverse.map opposite

/-- Length and charged preparation calls are unchanged by inversion. -/
theorem backward_cost (L : List (Fin 6)) :
    (backward L).length = L.length ∧
    ExactAmplification.calls (backward L) = ExactAmplification.calls L := by
  refine ⟨by simp [backward],?_⟩
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [backward,ExactAmplification.calls,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,List.filter_append,List.length_append] at *
    rw [ih]
    simp only [List.filter_cons,opposite_call,List.filter_nil]
    split <;> simp [add_comm]

/-- Execution with an arbitrary input, including a localized starting
state for the inverse program. -/
def execute (r : ℝ) (L : List (Fin 6)) (v : H × H) :=
  L.foldl (fun u k => ExactAmplification.step A e P r k u) v

/-- Reversing the executed list recovers the complete original pair. -/
theorem undo_list (he : ‖e‖ = 1) (hp : ∀ v, P (P v) = P v) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (L : List (Fin 6)) (v : H × H) :
    execute A e P r (backward L) (execute A e P r L v) = v := by
  induction L generalizing v with
  | nil => rfl
  | cons k L ih =>
    have heq : backward (k::L) = backward L ++ [opposite k] := by simp [backward]
    rw [heq]
    change execute A e P r (backward L ++ [opposite k])
      (execute A e P r L (ExactAmplification.step A e P r k v)) = _
    rw [show ∀ u, execute A e P r (backward L ++ [opposite k]) u =
      ExactAmplification.step A e P r (opposite k) (execute A e P r (backward L) u)
      from fun u => by simp [execute],ih]
    exact undo_step A e P he hp hr hr' k v

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
