/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Control
public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Terms
public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Table
public import Qatlib.Papers.LindbladSim16.MainResults.SpinResponse.Block

@[expose] public section

/-!
# A linear Pauli expansion of the controlled Hamiltonian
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

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency (base stride index interval)
open Qatlib.Papers.LindbladSim16.MainResults.SpinResponse (tilt)
open Real

/-- One optional address bit, the sign within the address projection,
and the sign within the flag projection. -/
abbrev Label (n : ℕ) := Option (Fin n) × Bool × Bool

def number (n : ℕ) : Fin (4*n+4) ≃ Label n :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Label n) = 4*n+4 by
    simp [Label]
    omega)).symm

/-- The longitudinal coefficient from a single address bit,
before the difference of its two signed words. -/
def bitWeight (k : ℕ) (i : Fin n) : ℝ :=
  π*base k*stride n*2^i.val

/-- Only the second word of the constant block flips the spin. -/
def rotate (j : Option (Fin n)) (v : Bool) := j.isNone && v

def coefficient (k : ℕ) : Option (Fin n) → Bool → ℝ
  | none, false => 2*π*base k*(1+(stride n:ℝ))
  | none, true => tilt k
  | some i, false => bitWeight k i
  | some i, true => -bitWeight k i

/-- Signed real coefficient prior to moving its sign into the gate. -/
def signed (k : ℕ) (l : Label n) : ℝ :=
  if l.2.2 then -(coefficient k l.1 l.2.1/2) else coefficient k l.1 l.2.1/2

def letters (l : Label n) : Wires n → Fin 4 :=
  axis (rotate l.1 l.2.1) (Fin.cons l.2.2 (tap l.1 l.2.1))

/-- The two terms left after imposing the flag condition. -/
def piece (k : ℕ) (j : Option (Fin n)) :=
  ∑ v, (coefficient k j v:ℂ) • controlled (rotate j v) (tap j v)

theorem expansion (k : ℕ) (j : Option (Fin n)) (v : Bool) :
    (∑ a : Bool, (signed k (j,v,a):ℂ) • word (letters (j,v,a))) =
      (coefficient k j v:ℂ) • controlled (rotate j v) (tap j v) := by
  rw [Fintype.sum_bool,controlled]
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,letters,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  module

/-- An exact input list with one zero jump and 4n+4 terms in
each row. The system has n address, one flag and one spin qubit. -/
def input (n k : ℕ) : Lists (dim (Wires n)) 1 (4*n+4) where
  energy := terms (fun i => signed k (number n i)) (fun i => letters (number n i))
  hermitian := hermitian _ _
  jumps _ := terms (fun _ => 0) (fun _ _ => 0)

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
