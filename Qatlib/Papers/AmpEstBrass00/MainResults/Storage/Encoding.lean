/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Exact
public import Qatlib.Foundations.Information.States.PureStateMath.BitCarriers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving a finite count onto the common register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


open BitCarriers
open Matrix

variable {I J : Type}

/-- Split the encoded register into the active sector and unused labels. -/
def sectors (e : I ↪ J) : I ⊕ ((Set.range e)ᶜ : Set J) ≃ J :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

theorem active (e : I ↪ J) (i : I) : sectors e (Sum.inl i) = e i := rfl

/-- Zero padding of the state in a fixed code. -/
def encoded (e : I ↪ J) (ψ : QState I) : QState J :=
  (Sum.elim ψ (fun _ => 0)) ∘ (sectors e).symm

theorem amplitude (e : I ↪ J) (ψ : QState I) (i : I) : encoded e ψ (e i) = ψ i := by
  rw [← active,encoded,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem event (e : I ↪ J) (ψ : QState I) (S : Finset I) :
    MeasureProb (encoded e ψ) (S.map e) = MeasureProb ψ S := by
  simp only [MeasureProb,BornProb,Finset.sum_map,amplitude]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Extend a fixed gate by the identity on the unused labels. -/
def gate (e : I ↪ J) (U : Matrix I I ℂ) : Matrix J J ℂ :=
  reindexMatrix (sectors e) (fromBlocks U 0 0 1)

theorem gate_unitary (e : I ↪ J) (U : Matrix I I ℂ) (hU : U ∈ unitaryGroup I ℂ) :
    gate e U ∈ unitaryGroup J ℂ := by
  apply reindexMatrix_mem_unitaryGroup
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_eq_conjTranspose] at hU ⊢
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_one,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,zero_add,
    add_zero,hU,fromBlocks_one]

omit [DecidableEq I] in
theorem gate_action (e : I ↪ J) (U : Matrix I I ℂ) (ψ : QState I) :
    ApplyGate (gate e U) (encoded e ψ) = encoded e (ApplyGate U ψ) := by
  let V : Matrix (I ⊕ ((Set.range e)ᶜ : Set J)) (I ⊕ ((Set.range e)ᶜ : Set J)) ℂ :=
    fromBlocks U 0 0 1
  let x : QState (I ⊕ ((Set.range e)ᶜ : Set J)) := Sum.elim ψ (fun _ => 0)
  have hx : encoded e ψ ∘ (sectors e) = x := by
    funext k
    simp only [encoded,Function.comp_apply,Equiv.symm_apply_apply,x]
  change V.submatrix (sectors e).symm (sectors e).symm *ᵥ encoded e ψ = _
  rw [submatrix_mulVec_equiv _ _ _ (sectors e).symm,Equiv.symm_symm,hx]
  dsimp only [V]
  rw [fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,
    add_zero,zero_add]
  rfl

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
