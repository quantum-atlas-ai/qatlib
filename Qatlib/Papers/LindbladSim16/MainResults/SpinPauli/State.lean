/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Word
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Separation

@[expose] public section

/-!
# Controlled address and spin basis vectors
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

/-- Address x and spin b as a subset of occupied named wires. -/
def state (x : Reg n) (b : Bool) : Finset (Sites n) :=
  Finset.univ.filter (fun i => Option.elim i b x)

theorem spin (x : Reg n) (b : Bool) : decide (none ∈ state x b) = b := by
  simp [state]

theorem address (x : Reg n) (b : Bool) (i : Fin n) :
    decide (some i ∈ state x b) = x i := by
  simp [state]

theorem same {u : Finset (Sites n)} (x : Reg n) (b : Bool)
    (hs : decide (none ∈ u) = b) (ha : ∀ i, decide (some i ∈ u) = x i) :
    u = state x b := by
  ext i
  cases i with
  | none => simpa using congrArg (fun z => z = true) (hs.trans (spin x b).symm)
  | some i => simpa using congrArg (fun z => z = true) ((ha i).trans (address x b i).symm)

theorem inactive : state (fun _ : Fin n => false) false = ∅ := by
  ext i
  cases i <;> simp [state]

theorem distinct (x : Reg n) : state x false ≠ state x true := by
  intro he
  have h := spin x false
  rw [he,spin] at h
  contradiction

/-- A Pauli X or Z on the spin, multiplied by Z operators on
selected address wires. -/
def axis (u : Bool) (s : Reg n) : Sites n → Fin 4
  | none => if u then 1 else 3
  | some i => if s i then 3 else 0

def polarity (b : Bool) : ℂ := if b then -1 else 1

def changeSpin (u b : Bool) := if u then !b else b

def spinSign (u b : Bool) : ℂ := if u then 1 else polarity b

/-- Product of the signs from all addressed Z factors. -/
def phase (s x : Reg n) := ∏ i, polarity (s i && x i)

theorem spin_entry (u v b : Bool) (s : Reg n) :
    Native.letter (axis u s none) v b =
      if v = changeSpin u b then spinSign u b else 0 := by
  cases u <;> cases v <;> cases b <;>
    simp [axis,flip_letter,sign_letter,changeSpin,spinSign,polarity,PauliX,PauliZ,permMatrix]

theorem bit_entry (u v b : Bool) (s : Reg n) (i : Fin n) :
    Native.letter (axis u s (some i)) v b =
      if v = b then polarity (s i && b) else 0 := by
  cases v <;> cases b <;> cases h : s i <;>
    simp [axis,h,sign_letter,identity_letter,polarity,PauliZ]

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
