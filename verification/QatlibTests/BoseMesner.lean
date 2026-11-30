/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.AssocScheme.BoseMesner

set_option warningAsError true

open Qatlib.Foundations.AssocScheme
open scoped BigOperators

private def binaryRelations : AssociationRelations Bool Bool where
  label := fun u v => decide (u ≠ v)
  diagonal := false
  reverseClass := Equiv.refl Bool
  diagonal_iff := by decide
  reverse_label := by decide

example : relationAdjacency (K := ℕ) binaryRelations false = 1 :=
  relationAdjacency_diagonal binaryRelations

example : relationIntersectionCount binaryRelations true true false false = 1 :=
  by decide

example :
    (relationAdjacency (K := ℕ) binaryRelations true *
      relationAdjacency binaryRelations true : Matrix Bool Bool ℕ)
      false false = 1 :=
  relationAdjacency_mul_apply binaryRelations true true false false

example : ∃ counts : Bool → ℕ,
    relationAdjacency (K := ℕ) binaryRelations true * relationAdjacency binaryRelations true =
      ∑ k, counts k • relationAdjacency binaryRelations k := by
  apply exists_relationAdjacency_mul_expansion
  · decide
  · decide

private def singletonRelations : AssociationRelations Unit Bool where
  label := fun _ _ => false
  diagonal := false
  reverseClass := Equiv.refl Bool
  diagonal_iff := by decide
  reverse_label := fun _ _ => rfl

example : relationAdjacency (K := ℕ) singletonRelations true = 0 := by
  ext u v
  rfl

example :
    relationAdjacency (K := ℕ) singletonRelations false *
        relationAdjacency singletonRelations false =
      ∑ k : Bool, (1 : ℕ) • relationAdjacency singletonRelations k := by
  refine relationAdjacency_mul_expansion singletonRelations false false (fun _ => 1) ?_
  intro u v
  cases u
  cases v
  decide
