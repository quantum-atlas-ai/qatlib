/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Action

@[expose] public section

/-!
# Controlling a Pauli on the flag wire by two ordinary words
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

/-- Data positions are an address, a flag and a spin. -/
abbrev Wires (n : ℕ) := Sites (n+1)

/-- A coherence between an active address and the all-zero state
of the inactive branch. -/
def active (x : Reg n) (b : Bool) :=
  probe (state (Fin.cons true x) b)

/-- Control a signed spin Pauli on the flag being true. -/
def controlled (u : Bool) (s : Reg n) : Operator (dim (Wires n)) :=
  (1/2:ℂ) • (word (axis u (Fin.cons false s)) - word (axis u (Fin.cons true s)))

theorem phase_cons (a : Bool) (s x : Reg n) :
    phase (Fin.cons a s) (Fin.cons true x) = polarity a * phase s x := by
  simp [phase,Fin.prod_univ_succ]

theorem controlled_action (u : Bool) (s x : Reg n) (b : Bool) :
    controlled u s * active x b =
      (spinSign u b * phase s x) • active x (changeSpin u b) := by
  rw [controlled,Matrix.smul_mul,Matrix.sub_mul,active,action,action,phase_cons,phase_cons]
  simp only [show polarity true = -1 from rfl,show polarity false = 1 from rfl,
    one_mul,neg_one_mul,mul_neg,neg_smul,active]
  module

theorem controlled_inactive (u : Bool) (s : Reg n) :
    controlled u s * probe (∅ : Finset (Wires n)) = 0 := by
  rw [controlled,Matrix.smul_mul,Matrix.sub_mul,blank,blank,sub_self,smul_zero]

/-- A single optional Z position in addition to the spin and flag. -/
def tap (j : Option (Fin n)) (v : Bool) : Reg n :=
  fun i => decide (j = some i) && v

theorem tap_none (v : Bool) (x : Reg n) : phase (tap none v) x = 1 := by
  simp [phase,tap,polarity]

theorem tap_false (j : Option (Fin n)) (x : Reg n) : phase (tap j false) x = 1 := by
  simp [phase,tap,polarity]

theorem tap_true (j : Fin n) (x : Reg n) :
    phase (tap (some j) true) x = polarity (x j) := by
  rw [phase,Finset.prod_eq_single j]
  · simp [tap]
  · intro i _ hi
    simp [tap,Ne.symm hi,polarity]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
