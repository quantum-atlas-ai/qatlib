/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Compare
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.All
public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Layout

@[expose] public section

/-!
# Turning physical subregisters into available Boolean signals
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Boolean

open scoped Classical
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits source Net Signals)

variable {I J X : Type} {n k b a c d : ℕ}
variable {A B : Signals I} {p q : I → Bool}

open Qatlib.Papers.LindbladSim16.MainResults.Native (pair many space)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal (Reads)

theorem read {e : X ↪ Reg n} {f : J ↪ Reg b} {x : I → X} {p : X → J}
    (hc : bits (fun i => e (x i)) ⊆ A) (h : Reads e f p) :
    bits (fun i => f (p (x i))) ⊆ A := by
  obtain ⟨w,hw⟩ := h
  rintro _ ⟨j,rfl⟩
  exact hc ⟨w j,funext fun i => hw (x i) j⟩

theorem direct {e : I ↪ Reg n} {f : X ↪ Reg b} {p : I → X}
    (h : Reads e f p) : bits (fun i => f (p i)) ⊆ source e :=
  read (x:=id) Set.subset_union_left h

theorem pair_bits {e : X ↪ Reg n} {f : J ↪ Reg b} {x : I → X × J}
    (hx : bits (fun i => e (x i).1) ⊆ A) (hy : bits (fun i => f (x i).2) ⊆ A) :
    bits (fun i => pair e f (x i)) ⊆ A := by
  rintro _ ⟨j,rfl⟩
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · exact hx ⟨l,funext fun i => (Native.prefix_read _ _ _).symm⟩
  · exact hy ⟨l,funext fun i => (Native.suffix_read _ _ _).symm⟩

theorem many_bits {e : X ↪ Reg b} {x : I → Fin n → X}
    (hx : ∀ j, bits (fun i => e (x i j)) ⊆ A) :
    bits (fun i => many e n (x i)) ⊆ A := by
  induction n with
  | zero =>
    rintro _ ⟨j,rfl⟩
    exact Fin.elim0 j
  | succ n ih =>
    exact pair_bits (x:=fun i => (x i 0,fun j : Fin n => x i j.succ))
      (hx 0) (ih (x:=fun i j => x i j.succ) (fun j => hx j.succ))

theorem first_bits {e : X ↪ Reg n} {f : J ↪ Reg b} {x : I → X × J}
    (hx : bits (fun i => pair e f (x i)) ⊆ A) :
    bits (fun i => e (x i).1) ⊆ A :=
  read hx (Reads.first _ _)

theorem second_bits {e : X ↪ Reg n} {f : J ↪ Reg b} {x : I → X × J}
    (hx : bits (fun i => pair e f (x i)) ⊆ A) :
    bits (fun i => f (x i).2) ⊆ A :=
  read hx (Reads.second _ _)

theorem constants_from (hp : p ∈ A) :
    Net A (Set.range (fun b : Bool => fun _ : I => b)) 2 := by
  have he := (available hp).unary (fun _ => true)
  have hf := (available hp).unary (fun _ => false)
  refine (Net.both he hf).right ?_
  rintro _ ⟨b,rfl⟩
  cases b
  · exact .inr rfl
  · exact .inl rfl

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
