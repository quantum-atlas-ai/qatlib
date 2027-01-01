/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Key
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Natural
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Route

@[expose] public section

/-!
# Sorting complete binary event records at linear comparator cost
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

/-- Physical bit width of a time-stamped record. -/
def width (a b : ℕ) := 1+(space 1 b+a)

/-- The time order key is evaluated without changing the stored time. -/
def code (e : X ↪ Reg a) (b : ℕ) : Event (2^b) X ↪ Reg (width a b) :=
  pair digit (pair (timeCode b) e)

variable {e : X ↪ Reg a} {x y : I → Event (2^b) X}

theorem flag (hx : bits (fun i => code e b (x i)) ⊆ A) :
    (fun i => (x i).1) ∈ A :=
  Boolean.first_bits (e:=digit) (f:=pair (timeCode b) e) (x:=x) hx ⟨0,rfl⟩

theorem time (hx : bits (fun i => code e b (x i)) ⊆ A) :
    bits (fun i => timeCode b (x i).2.1) ⊆ A :=
  Boolean.first_bits (Boolean.second_bits (e:=digit) (f:=pair (timeCode b) e) (x:=x) hx)

theorem payload (hx : bits (fun i => code e b (x i)) ⊆ A) :
    bits (fun i => e (x i).2.2) ⊆ A :=
  Boolean.second_bits (Boolean.second_bits (e:=digit) (f:=pair (timeCode b) e) (x:=x) hx)

theorem order_bit (hx : bits (fun i => code e b (x i)) ⊆ A)
    (hy : bits (fun i => code e b (y i)) ⊆ A) :
    Has A (fun i => decide (key (x i) ≤ key (y i))) (2+4*b+1+1) := by
  have ht := Boolean.le_from (flag hx)
    (Boolean.time_digits (time hy)) (Boolean.time_digits (time hx))
  have h₁ := ht.binary (Boolean.available (flag hx)) (fun u v => v && u)
  have h₂ := h₁.binary (Boolean.available (flag hy)) (fun u v => !v || u)
  exact h₂.eq fun i => (compare (x i) (y i)).symm

/-- The bound charges both output records in full. -/
def compareCost (a b : ℕ) := (2+4*b+1+1)+(width a b*3+width a b*3)

theorem comparator (I : Type) (e : X ↪ Reg a) (b : ℕ) :
    Compares (code e b) key I (compareCost a b) :=
  Boolean.compare_route _ _ (fun _ _ _ => order_bit)

theorem sorted_fields (e : X ↪ Reg a) (x : I → Fin (ports d) → Event (2^b) X) :
    Net (fields (code e b) x)
      (fields (code e b) (fun i => Bitonic.sort key d (x i)))
      (ports d*d^2*compareCost a b) :=
  Bitonic.sort_price _ _ (comparator I e b) d x

end Qatlib.Papers.LindbladSim16.MainResults.Events
