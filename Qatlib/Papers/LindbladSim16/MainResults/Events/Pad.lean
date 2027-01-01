/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Lookup
public import Qatlib.Papers.LindbladSim16.MainResults.Events.Collision

@[expose] public section

/-!
# Padding events to a sorting network width
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Native (digit pair space)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeCode)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (fields ports Compares)
variable {a : ℕ} {A : Signals I}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small)
variable {l : ℕ}

/-- Additional slots are inactive and carry an arbitrary fixed payload. -/
def pad (_hl : n ≤ l) (o : Fin r) (z : X) (x : Fin n → Event r X) (i : Fin l) : Event r X :=
  if hi : i.val < n then x ⟨i.val,hi⟩ else (false,o,z)

theorem pad_at (hl : n ≤ l) (o : Fin r) (z : X) (x : Fin n → Event r X) (i : Fin n) :
    pad hl o z x (i.castLE hl) = x i :=
  dite_eq_left i.isLt

theorem pad_unique (hl : n ≤ l) (o : Fin r) (z : X) (x : Fin n → Event r X) :
    Unique (pad hl o z x) ↔ Unique x := by
  constructor
  · intro hp i j hi hj he
    have him := hp (i.castLE hl) (j.castLE hl)
    rw [pad_at,pad_at] at him
    exact Fin.ext (congrArg (fun i : Fin l => i.val) (him hi hj he))
  · intro hx i j hi hj he
    unfold pad at hi hj he
    split at hi
    next h₁ =>
      split at hj
      next h₂ =>
        rw [dite_eq_left h₁,dite_eq_left h₂] at he
        exact Fin.ext (congrArg (fun i : Fin n => i.val) (hx _ _ hi hj he))
      next => contradiction
    next => contradiction

theorem pad_live (hl : n ≤ l) (o : Fin r) (z : X) (x : Fin n → Event r X) :
    live (pad hl o z x) = live x := by
  rw [live_eq,live_eq]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hl) (fun i j h =>
    Fin.ext (congrArg (fun i : Fin l => i.val) h)) _ _ ?_ ?_
  · intro i hi
    have hn : ¬ i.val < n := fun h => hi ⟨⟨i.val,h⟩,rfl⟩
    simp [pad,hn]
  · intro i
    rw [pad_at]

theorem pad_covers [DecidableEq X] (hl : n ≤ l) (o : Fin r) (z : X)
    {x : Fin n → Event r X} {a : Small z r h} (hc : Covers x a) :
    Covers (pad hl o z x) a := by
  intro i u
  rw [←hc]
  constructor
  · rintro ⟨j,hj⟩
    rw [pad] at hj
    split at hj
    next h => exact ⟨⟨j.val,h⟩,hj⟩
    next => simp at hj
  · rintro ⟨j,hj⟩
    exact ⟨j.castLE hl,(pad_at _ _ _ _ _).trans hj⟩

theorem pad_fields (hc : Constants A) (hl : n ≤ l) (o : Fin (2^b)) (z : X)
    {e : X ↪ Reg a} {x : I → Fin n → Event (2^b) X}
    (hv : fields (code e b) x ⊆ A) :
    fields (code e b) (fun i => pad hl o z (x i)) ⊆ A := by
  refine Set.iUnion_subset fun j => ?_
  by_cases hj : j.val < n
  · simp only [pad,dite_eq_left hj]
    exact (Bitonic.read _ x _).trans hv
  · simp only [pad,dite_eq_right hj]
    exact Boolean.constant_bits hc _

end Qatlib.Papers.LindbladSim16.MainResults.Events
