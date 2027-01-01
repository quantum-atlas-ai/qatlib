/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Ports

@[expose] public section

/-!
# Exact row and column replies including padding and values
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalSlots

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots Sparse)
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {D d n m q b : ℕ} {A : Operator D} {M : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Entries Reports)

/-- Padded sparse access in a given direction, supplying the position
and complex value of the selected nonzero. A column query interchanges
indices and does not conjugate the value. -/
def replies (R : Slots d A) (column : Bool) : Entries D d :=
  if column then
    fun j k => (lookup (R.col j) k).map fun i => (i,A i j)
  else
    fun i k => (lookup (R.row i) k).map fun j => (j,A i j)

private theorem reported {u : Fin D → ℂ} (r : {i // u i ≠ 0} ↪ Fin d)
    (i : Fin D) (z : ℂ) :
    (∃ k, (lookup r k).map (fun j => (j,u j)) = some (i,z)) ↔
      u i ≠ 0 ∧ z = u i := by
  constructor
  · rintro ⟨k,h⟩
    cases he : lookup r k with
    | none => rw [he] at h; contradiction
    | some j =>
      rw [he,Option.map_some] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hn,_⟩ := (lookup_iff _ _ _).mp he
      exact ⟨hn,rfl⟩
  · rintro ⟨h,rfl⟩
    refine ⟨r ⟨i,h⟩,?_⟩
    rw [show lookup r (r ⟨i,h⟩) = some i from (lookup_iff _ _ _).mpr ⟨h,rfl⟩]
    rfl

theorem row_report (R : Slots d A) : Reports (replies R false) A :=
  fun i j z => reported (u:=A i) (R.row i) j z

theorem column_report (R : Slots d A) : Reports (replies R true) Aᵀ :=
  fun j i z => reported (u:=fun v => A v j) (R.col j) i z

theorem row_reply (R : Slots d A) (i : Fin D) (k : Fin d × Fin d) :
    (replies R false i k.1).map Prod.fst = (ports R k).row i := by
  change ((lookup (R.row i) k.1).map (fun j => (j,A i j))).map Prod.fst = _
  simp [ports]
  cases lookup (R.row i) k.1 <;> rfl

theorem column_reply (R : Slots d A) (i : Fin D) (k : Fin d × Fin d) :
    (replies R true i k.2).map Prod.fst = (ports R k).col i := by
  change ((lookup (R.col i) k.2).map (fun j => (j,A j i))).map Prod.fst = _
  simp [ports]
  cases lookup (R.col i) k.2 <;> rfl

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
