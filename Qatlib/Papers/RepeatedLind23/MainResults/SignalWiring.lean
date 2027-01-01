/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalChannel
public import Qatlib.Papers.RepeatedLind23.MainResults.VariableRun
public import Qatlib.Concepts.Linear.Access.BlockEncoding.StateBlockEncoding.Basic

@[expose] public section

/-!
# The local register of a signal pulse

The active register contains the three signal bits, the label and the
physical bath qubit. A fixed permutation puts the system at the input of
the same matrix word used for immediate discard.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CoherentSim.CoherentOAA

variable {D : ℕ} {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Workspace and the bath qubit at one occurrence. -/
abbrev Register (J : Type) := Host (J × Fin 2)

/-- The storage order is system first. The signal word expects the auxiliary bits first. -/
def wire (D : ℕ) (J : Type) : (Fin D × Register J) ≃ Host (J × (Fin D × Fin 2)) where
  toFun := fun (i,a,b,c,j,q) => (a,b,c,j,i,q)
  invFun := fun (a,b,c,j,i,q) => (i,a,b,c,j,q)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The local input with initialized label, signal bits and the requested bath state. -/
def localInput (z : J) (B : Operator 2) : Matrix (Register J) (Register J) ℂ :=
  initial (I := Fin 2) z * B * (initial (I := Fin 2) z)ᴴ

/-- The local input is a density operator for every physical bath state. -/
theorem local_density (z : J) {B : Operator 2} (hb : IsDensityOperator B) :
    (localInput z B).PosSemidef ∧ (localInput z B).trace = 1 := by
  unfold localInput
  refine ⟨hb.1.mul_mul_conjTranspose_same _,?_⟩
  have hi := initial_isometry (I := Fin 2) z
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show (initial (I := Fin 2) z)ᴴ * initial (I := Fin 2) z = 1 from hi, Matrix.one_mul, hb.2]

private theorem lift_entry {A H K : Type} [Fintype H] [DecidableEq H]
    (a : A → ℂ) (M : Matrix H K ℂ) (u : A) (j : H) (k : K) :
    (prepareLift (I := H) a * M) (u,j) k = a u * M j k := by
  simp [Matrix.mul_apply,prepareLift,ite_mul]

/-- Coefficients of the clean auxiliary frame. -/
def amplitude (z : J) (a b c : Bool) (j : J) : ℂ :=
  if a = false then realPartAmplitude b * (realPartAmplitude c * Ket z j) else 0

private theorem initial_entry (z : J) (a b c : Bool) (j : J) (i k : I) :
    initial z (a,b,c,j,i) k = if i = k then amplitude z a b c j else 0 := by
  simp only [initial,frame,scaleEightFrame,hamiltonianFrame,averageFrame,lift_entry]
  by_cases h : i = k <;> simp [amplitude,prepareLift,h]

private theorem clean_entry (z : J) (X : Matrix I I ℂ)
    (a b c : Bool) (j : J) (i : I) (d e f : Bool) (l : J) (k : I) :
    (initial (I := I) z * X * (initial (I := I) z)ᴴ) (a,b,c,j,i) (d,e,f,l,k) =
      amplitude z a b c j * X i k * star (amplitude z d e f l) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,initial_entry,
    ite_mul,apply_ite (starRingEnd ℂ),mul_ite]

/-- Attaching the local initialized register agrees with applying the clean frame
to the joint system and bath input. -/
theorem wire_input (z : J) (B : Operator 2) (X : Operator D) :
    Matrix.reindex (wire D J) (wire D J) (X ⊗ₖ localInput z B) =
      initial (I := Fin D × Fin 2) z * (X ⊗ₖ B) * (initial (I := Fin D × Fin 2) z)ᴴ := by
  ext ⟨a,b,c,j,i,q⟩ ⟨d,e,f,l,k,r⟩
  change X i k * (localInput z B (a,b,c,j,q) (d,e,f,l,r)) = _
  rw [localInput, clean_entry, clean_entry, Matrix.kronecker_apply]
  ring

/-- Reordering a signal word to system-first storage leaves it unitary. -/
theorem wired_unitary {U : Matrix (Host (J × Fin D × Fin 2)) (Host (J × Fin D × Fin 2)) ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    Matrix.reindex (wire D J).symm (wire D J).symm U ∈ Matrix.unitaryGroup _ ℂ :=
  unitaryGroup_reindex _ hu

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
