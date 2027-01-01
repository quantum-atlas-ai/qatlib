/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Network
import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Order

@[expose] public section

/-!
# Sorting preserves all records including duplicates and padding
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

variable (key : X → ℕ)

theorem pair_perm (x y : Fin n → X) :
    ((List.ofFn fun i => low key (x i) (y i)) ++
      List.ofFn fun i => high key (x i) (y i)).Perm (List.ofFn x ++ List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [List.ofFn_succ,List.cons_append]
    refine (List.Perm.cons _ List.perm_middle).trans ?_
    refine List.Perm.trans ?_ (List.Perm.cons _ List.perm_middle.symm)
    by_cases h : key (x 0) ≤ key (y 0)
    · rw [low,high,ite_eq_left h,ite_eq_left h]
      exact he.cons _ |>.cons _
    · rw [low,high,ite_eq_right h,ite_eq_right h]
      exact (List.Perm.swap _ _ _).trans ((he.cons _).cons _)

theorem split (x : Fin (n+n) → X) :
    List.ofFn x = List.ofFn (first x) ++ List.ofFn (second x) :=
  List.ofFn_add

theorem merge_perm (d : ℕ) (x : Fin (ports d) → X) :
    (List.ofFn (merge key d x)).Perm (List.ofFn x) := by
  induction d with
  | zero => rw [merge]
  | succ d ih =>
    erw [merge,List.ofFn_fin_append,split (n:=ports d) x]
    exact ((ih _).append (ih _)).trans (pair_perm key (first x) (second x))

theorem sort_perm (d : ℕ) (x : Fin (ports d) → X) :
    (List.ofFn (sort key d x)).Perm (List.ofFn x) := by
  induction d with
  | zero => rw [sort]
  | succ d ih =>
    rw [sort]
    refine (merge_perm key _ _).trans ?_
    unfold reverse
    erw [List.ofFn_fin_append,split (n:=ports d) x,
      Qatlib.Papers.LindbladSim16.MainResults.Addressed.reverse_records]
    exact (ih _).append ((List.reverse_perm _).trans (ih _))

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
