/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Network
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Pad

@[expose] public section

/-!
# Binary comparator cost on complete records
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits Net Signals)

variable (code : X → Reg b) (key : X → ℕ) {A : Signals I}

/-- The accessible fields of a vector of records. -/
def fields (x : I → Fin n → X) : Signals I :=
  ⋃ i, bits (fun a => code (x a i))

/-- A fixed Boolean cost to compare two keys and route every payload
digit, including the digits not involved in the comparison. -/
def Compares (I : Type) (k : ℕ) :=
  ∀ (A : Signals I) (x y : I → X),
    bits (fun a => code (x a)) ⊆ A → bits (fun a => code (y a)) ⊆ A →
    Net A (bits (fun a => code (low key (x a) (y a))) ∪
      bits (fun a => code (high key (x a) (y a)))) k

theorem read (x : I → Fin n → X) (i : Fin n) :
    bits (fun a => code (x a i)) ⊆ fields code x :=
  Set.subset_iUnion (fun j => bits (fun a => code (x a j))) i

theorem subvector (x : I → Fin n → X) (v : Fin d → Fin n) :
    fields code (fun a i => x a (v i)) ⊆ fields code x :=
  Set.iUnion_subset fun i => read _ x (v i)

theorem combine {x y : I → Fin n → X} :
    fields code (fun a => Fin.append (x a) (y a)) ⊆ fields code x ∪ fields code y := by
  refine Set.iUnion_subset fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact Set.Subset.trans (read _ x j) Set.subset_union_left
  · simp only [Fin.append_right]
    exact Set.Subset.trans (read _ y j) Set.subset_union_right

theorem compare_layer (hc : Compares code key I k) (x : I → Fin (n+n) → X) :
    Net (fields code x)
      (fields code (fun a => lower key (x a)) ∪ fields code (fun a => upper key (x a)))
      (n*k) := by
  let F := fun i : Fin n =>
    bits (fun a => code (lower key (x a) i)) ∪ bits (fun a => code (upper key (x a) i))
  have he : ∀ i, Net (fields code x) (F i) k := fun i =>
    hc _ (fun a => first (x a) i) (fun a => second (x a) i)
      (read _ x (i.castAdd n)) (read _ x (i.natAdd n))
  have h := Net.all F he
  rw [Fintype.card_fin] at h
  refine h.right (Set.union_subset (Set.iUnion_subset fun i => ?_)
    (Set.iUnion_subset fun i => ?_))
  · exact Set.Subset.trans Set.subset_union_left (Set.subset_iUnion F i)
  · exact Set.Subset.trans Set.subset_union_right (Set.subset_iUnion F i)

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
