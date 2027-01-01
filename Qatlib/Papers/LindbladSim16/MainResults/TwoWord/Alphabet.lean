/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Records

@[expose] public section

/-!
# A linear number of possible factors for the Euler selector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

/-- One original control record with its phase-enable bit. -/
abbrev Record (m q : ℕ) := Bool × Option (Fin m) × Label m q

/-- A token denotes the identity, a single term, or one side of a
rate product. The two term indices never need a joint table. -/
abbrev Token (m q : ℕ) :=
  Unit ⊕ (Bool × Option (Fin m) × Fin q) ⊕ (Bool × Bool × Fin m × Fin q)

theorem card (m q : ℕ) :
    Fintype.card (Token m q) = 1 + 2*(m+1)*q + 4*m*q := by
  simp only [Token,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_unit,Fintype.card_bool]
  ring

/-- Put the second word of a rate product first in physical time.
This map does not depend on coefficients or on gates. -/
def split (x : Record m q) : Fin 2 → Token m q :=
  match x with
  | (p,j,.inr (.inl k)) => ![.inr (.inl (p,j,k)),.inl ()]
  | (p,none,.inr (.inr (j,k,l))) =>
    ![.inr (.inr (p,false,j,l)),.inr (.inr (p,true,j,k))]
  | _ => ![.inl (),.inl ()]

/-- A disabled record still performs the specified Pauli product. -/
def phasedGate (p : Bool) (z : ℂ) (U : Operator D) :=
  if p then coefficientPhase z • U else U

theorem phased_string {d : Fin D ≃ Reg n} {U : Operator D} (hu : IsString d U)
    (p : Bool) (z : ℂ) : IsString d (phasedGate p z U) := by
  unfold phasedGate
  split
  · exact hu.phase z
  · exact hu

variable (L : Lists D m q) (t : ℝ)

/-- The actual small table. The left rate term carries the time
factor and the conjugated coefficient. -/
def run : Token m q → Operator D
  | .inl _ => 1
  | .inr (.inl (p,j,k)) => phasedGate p (L.coeff t j (.inr (.inl k))) (L.gate j (.inr (.inl k)))
  | .inr (.inr (p,false,j,k)) =>
    phasedGate p ((L.jumps j).coeff k) ((L.jumps j).gate k)
  | .inr (.inr (p,true,j,k)) =>
    phasedGate p ((-(t:ℂ)/2) * star ((L.jumps j).coeff k)) (((L.jumps j).gate k)ᴴ)

theorem products {d : Fin D ≃ Reg n} (hp : ProductLists d L) (x : Token m q) :
    IsString d (run L t x) := by
  rcases x with _ | ⟨p,j,k⟩ | ⟨p,s,j,k⟩
  · exact IsString.one d
  · exact phased_string (hp.gate _ _) _ _
  · cases s
    · exact phased_string (hp.2 j k) _ _
    · exact phased_string (hp.2 j k).adjoint _ _

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
