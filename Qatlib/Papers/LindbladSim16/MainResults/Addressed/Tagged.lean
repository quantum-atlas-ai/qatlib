/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Price

@[expose] public section

/-!
# Reuse the original two projections with redundant readout registers

Both checks operate directly on flag bits. Their correctness is an
identity on every valid logical label, independent of the extra records.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

/-- Physical bits checking the initial label and the success indicator. -/
def Tagged (e : J × A ↪ Reg b) (j₀ : J) (z : A) : Prop :=
  ∃ i l, (∀ x, e x i = decide (x = (j₀,z))) ∧ (∀ x, e x l = passed z x)

theorem tagged (R : Rows D J A) (z : J × A) (r h : ℕ) :
    Tagged (code R z r h) (vacant z.1 r h) (vacant z r h) := by
  let M := rawWidth J A r h
  let T := space (width (Fintype.card (Bool × J × A))) h
  have he (x : LabelPair z r h) (i : Fin 2) :
      code R z r h x ((i.castAdd M).castAdd T) =
        ![decide (x = (vacant z.1 r h,vacant z r h)),passed (vacant z r h) x] i :=
    (store_read (base z r h) (field J A) (records R z) x (i.castAdd M)).trans
      (prefix_read ![decide (x = (vacant z.1 r h,vacant z r h)),passed (vacant z r h) x]
        (pair (sparse z.1 r h) (sparse z r h) x) i)
  exact ⟨((0:Fin 2).castAdd M).castAdd T,((1:Fin 2).castAdd M).castAdd T,
    fun x => he x 0,fun x => he x 1⟩

variable {e : J × A ↪ Reg b} {j₀ : J} {z : A}

theorem Tagged.success (he : Tagged e j₀ z) :
    Compiles (tape e 1) (mark (Circuit.success z 1)) (256*(1+1)^2) := by
  obtain ⟨_,l,_,hl⟩ := he
  exact check_all e l (passed z) hl 1

theorem Tagged.initial (he : Tagged e j₀ z) :
    Compiles (tape e 1) (mark (fun a => decide (a = Circuit.initial j₀ z 1)))
      (256*(1+1)^2) := by
  obtain ⟨i,_,hi,_⟩ := he
  let p : J × A → Bool := fun x => decide (x = (j₀,z))
  have hv : (fun a : Tape J A 1 => decide (a = Circuit.initial j₀ z 1)) =
      (fun a => Circuit.all p a.1 && !a.2) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Circuit.initial,Prod.ext_iff,Bool.and_eq_true,all_iff,
      Bool.not_eq_true',p,funext_iff]
  rw [hv]
  exact check_all e i p hi 1

theorem global_sign (e : J × A ↪ Reg b) : Compiles (tape e 1) (-1) (denseCost 1) := by
  have h : (-1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hv := (dense digit (by decide) h).right (many e 1)
  have hn (K : Type) [DecidableEq K] :
      (1 : Matrix K K ℂ) ⊗ₖ (-1 : Matrix Bool Bool ℂ) = -1 := by
    ext ⟨a,x⟩ ⟨c,y⟩
    rw [Matrix.kronecker_apply,Matrix.one_apply]
    by_cases ha : a=c <;> by_cases hx : x=y <;> simp [ha,hx]
  rw [hn] at hv
  exact hv

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
