/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Slots
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Table

@[expose] public section

/-!
# Padded coherent positions in both sparse lookup directions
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

/-- Two fixed slots, one for a row lookup and one for a column
lookup. A missing entry has a separate validity bit. -/
structure Ports (D : ℕ) where
  /-- Position reported by the fixed slot in each row. -/
  row : Fin D → Option (Fin D)
  /-- Position reported by the fixed slot in each column. -/
  col : Fin D → Option (Fin D)

/-- Invert one slot assignment at one line. -/
def lookup {p : Fin D → Prop} (r : {i // p i} ↪ Fin d) :=
  Function.extend r (fun x => some x.val) (fun _ => none)

theorem lookup_iff {p : Fin D → Prop} (r : {i // p i} ↪ Fin d)
    (k : Fin d) (i : Fin D) :
    lookup r k = some i ↔ ∃ h : p i, r ⟨i,h⟩ = k := by
  constructor
  · intro h
    by_cases he : ∃ x, r x = k
    · obtain ⟨⟨j,hj⟩,rfl⟩ := he
      rw [lookup,r.injective.extend_apply] at h
      cases Option.some.inj h
      exact ⟨hj,rfl⟩
    · rw [lookup,Function.extend_apply' _ _ _ he] at h
      contradiction
  · rintro ⟨hi,rfl⟩
    exact r.injective.extend_apply _ _ _

/-- A row and column slot pair extracted from the original access
layout. No global extension of a partial permutation is used. -/
def ports (R : Slots d A) (k : Fin d × Fin d) : Ports D :=
  ⟨fun i => lookup (R.row i) k.1,fun j => lookup (R.col j) k.2⟩

theorem reciprocal (R : Slots d A) (k : Fin d × Fin d) (i j : Fin D) :
    (ports R k).row i = some j ∧ (ports R k).col j = some i ↔
      ∃ h : A i j ≠ 0, (R.row i ⟨j,h⟩,R.col j ⟨i,h⟩) = k := by
  simp only [ports,lookup_iff]
  constructor
  · rintro ⟨⟨h,h₁⟩,⟨_,h₂⟩⟩
    exact ⟨h,Prod.ext h₁ h₂⟩
  · rintro ⟨h,he⟩
    exact ⟨⟨h,congrArg Prod.fst he⟩,⟨h,congrArg Prod.snd he⟩⟩

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
