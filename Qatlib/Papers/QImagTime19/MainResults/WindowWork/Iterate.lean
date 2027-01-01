/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Vector
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Skipping omitted filters in each prescribed prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowWork

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters endpoint endpoint_zero endpoint_succ pairSum pairSum_eq
   embedded filterTable embedded_filter sequence normalized_readout tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor tensor_amp)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state)

open Resource.DenseElimination
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space place seed transitions)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {a : Fin N → State Bool} {τ β : ℝ}
    {p : Fin N ↪ (Fin d → ℤ)}

variable [NeZero m]

/-- Number of active matrix-vector updates in a prefix. -/
def retained (F : Fin m → Finset (Fin N)) (T : Finset (Fin N)) (L : ℕ) :=
  ∑ i : Fin L, if F (index m i.val) ⊆ T then 1 else 0

theorem retained_succ (F : Fin m → Finset (Fin N)) (T : Finset (Fin N)) (L : ℕ) :
    retained F T (L+1) = retained F T L + if F (index m L) ⊆ T then 1 else 0 := by
  rw [retained,Fin.sum_univ_castSucc]
  rfl

/-- Only two local vectors need to be live during this forward
recurrence. An omitted term returns its input with no arithmetic. -/
def iterate (T : Finset (Fin N)) (a : Fin N → State Bool) (K : Filters F) :
    ℕ → Run (Space T → ℂ)
  | 0 => start T a
  | l+1 => (iterate T a K l).bind fun x =>
    if F (index m l) ⊆ T then applyMatrix (transitions T K l) x else ⟨x,0⟩

variable (T : Finset (Fin N)) (a : Fin N → State Bool) (K : Filters F)

theorem iterate_value (L : ℕ) :
    (iterate T a K L).value = endpoint (transitions T K) (seed T a) L := by
  induction L with
  | zero =>
    funext x
    rw [iterate,start_value,endpoint_zero]
  | succ l ih =>
    funext x
    rw [iterate,endpoint_succ]
    simp only [Run.bind,ih]
    by_cases h : F (index m l) ⊆ T
    · rw [ite_eq_left h,apply_value]
    · simp [h,transitions,WindowData.transition,Matrix.one_apply,ite_mul]

theorem iterate_work (L : ℕ) :
    (iterate T a K L).work =
      2^T.card*(6*T.card) + retained F T L * (8*(2^T.card)^2) := by
  induction L with
  | zero => simp [iterate,start_work,retained]
  | succ l ih =>
    rw [iterate,retained_succ]
    simp only [Run.bind,ih]
    split <;> simp [apply_work,add_mul,add_assoc]

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
