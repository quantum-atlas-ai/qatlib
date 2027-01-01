/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Entry
public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Valid
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Tagged
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Network

@[expose] public section

/-!
# All phased selections on the original compressed control space
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker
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

open Qatlib.Papers.LindbladSim16.MainResults.Addressed (store base rawWidth Tagged)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (vacant)
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding (selections)

/-- Include both sparse control addresses, both checks and all
selector fields, even ones that are zero when idle. -/
def bits (m q r h : ℕ) :=
  2 + rawWidth (Option (Fin m)) (Label m q) r h + space (entryBits m q) h

variable (L : Lists D m q) (t : ℝ)

/-- The full compressed layout is an injection. Every preparation
on this layout pays for the complete physical code, including
the slot flags from the masses and coefficient support. -/
def layout (r h : ℕ) : LabelPair (bypass m q) r h ↪ Reg (bits m q r h) :=
  store (base (bypass m q) r h) (code m q) (records (L.rows t) (bypass m q))

theorem correct (x : LabelPair (bypass m q) r h) (i : Fin h) :
    op L t (records (L.rows t) (bypass m q) x i) =
      access (L.rows t) (records (L.rows t) (bypass m q) x i) :=
  product L t _ (enabled (L.rows t) (bypass m q) rfl x i)

/-- The h original selection layers are performed on the same
system register. There is no phase or support restriction on
the input lists. This cost excludes the two changes of basis. -/
theorem layers (d : Fin D ≃ Reg n) (hp : ProductLists d L) (r h : ℕ) :
    Compiles (pair (layout L t r h) d.toEmbedding)
      (selections (L.rows t) (bypass m q) r h).prod (h*price n m q) := by
  let R := L.rows t
  let z := bypass m q
  have hc : R.coeff z.1 z.2 = 1 := rfl
  have hg : R.gate z.1 z.2 = 1 := rfl
  have hv := Addressed.stored_selection (base z r h) (records R z) (entry L d hp t)
  have he (x : LabelPair z r h) :
      word (op L t) (records R z x) = word (access R) (records R z x) := by
    have h₁ := Addressed.word_map (op L t) (records R z x) (id : Fin h → Fin h)
    have h₂ := Addressed.word_map (access R) (records R z x) (id : Fin h → Fin h)
    have ht : (fun j => op L t (records R z x j)) = (fun j => access R (records R z x j)) :=
      funext (correct L t x)
    rw [ht] at h₁
    exact h₁.trans h₂.symm
  simp only [he,Addressed.records_eq R z hc hg] at hv
  rw [ControlEncoding.selections_prod (L.rows t) (bypass m q) rfl rfl r h]
  exact hv

private theorem tagged_store {I J A : Type} [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] (z : J × A) (e : I ↪ Reg b)
    (v : LabelPair z r h → Fin h → I) :
    Tagged (store (base z r h) e v) (vacant z.1 r h) (vacant z r h) := by
  let M := rawWidth J A r h
  let T := space b h
  have he (x : LabelPair z r h) (i : Fin 2) :
      store (base z r h) e v x ((i.castAdd M).castAdd T) =
        ![decide (x = (vacant z.1 r h,vacant z r h)),Circuit.passed (vacant z r h) x] i :=
    (Addressed.store_read (base z r h) e v x (i.castAdd M)).trans
      (prefix_read ![decide (x = (vacant z.1 r h,vacant z r h)),Circuit.passed (vacant z r h) x]
        (pair (Addressed.sparse z.1 r h) (Addressed.sparse z r h) x) i)
  exact ⟨((0:Fin 2).castAdd M).castAdd T,((1:Fin 2).castAdd M).castAdd T,
    fun x => he x 0,fun x => he x 1⟩

theorem tagged (r h : ℕ) :
    Tagged (layout L t r h) (vacant none r h) (vacant (bypass m q) r h) :=
  tagged_store (r:=r) (h:=h) (bypass m q) (code m q) (records (L.rows t) (bypass m q))

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
