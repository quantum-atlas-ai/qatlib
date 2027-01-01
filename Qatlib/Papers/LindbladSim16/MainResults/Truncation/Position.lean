/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Weight

@[expose] public section

/-!
# Lossless position encoding for a low-weight word

Each slot records one occupied position and its label, or an end marker.
The use of absolute positions also avoids the trailing run ambiguity in
the displayed reconstruction following Eq. (106).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [DecidableEq A] {z : A}

/-- Occupied positions of a low-weight word. -/
def support (a : Small z n h) := Finset.univ.filter fun i => a.val i ≠ z

theorem support_card (a : Small z n h) : (support a).card ≤ h := by
  simpa only [count_support,support] using a.property

/-- A sorted table of occupied positions and the values there. A
vacant slot has no position or label. -/
def encode (a : Small z n h) (j : Fin h) : Option (Fin n × A) :=
  if hj : j.val < (support a).card then
    let k := (support a).orderEmbOfFin rfl ⟨j.val,hj⟩
    some (k,a.val k)
  else none

theorem encode_occurs (a : Small z n h) (i : Fin n) (x : A) :
    (∃ j, encode a j = some (i,x)) ↔ a.val i = x ∧ a.val i ≠ z := by
  constructor
  · rintro ⟨j,hj⟩
    rw [encode] at hj
    split at hj
    next hk =>
      let k : Fin (support a).card := ⟨j.val,hk⟩
      have he := (support a).orderEmbOfFin_mem rfl k
      have hh : ((support a).orderEmbOfFin rfl k,a.val ((support a).orderEmbOfFin rfl k)) =
          (i,x) := Option.some.inj hj
      have hp := congrArg Prod.fst hh
      have hx := congrArg Prod.snd hh
      dsimp only at hp hx
      rw [hp] at he hx
      exact ⟨hx,(Finset.mem_filter.mp he).2⟩
    next => contradiction
  · rintro ⟨hx,hi⟩
    let e := (support a).orderIsoOfFin rfl
    let p : ↥(support a) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let k := e.symm p
    let j : Fin h := ⟨k.val,k.isLt.trans_le (support_card a)⟩
    have he : (support a).orderEmbOfFin rfl k = i :=
      congrArg Subtype.val (e.apply_symm_apply p)
    refine ⟨j,?_⟩
    rw [encode,dite_eq_left (show j.val < _ from k.isLt)]
    change some ((support a).orderEmbOfFin rfl k,a.val ((support a).orderEmbOfFin rfl k)) = _
    rw [he,hx]

/-- Two low-weight words with the same compressed labels are equal. -/
theorem encode_injective : Function.Injective (encode (z := z) (n := n) (h := h)) := by
  intro a b hab
  apply Subtype.ext
  funext i
  by_cases ha : a.val i = z
  · by_cases hb : b.val i = z
    · exact ha.trans hb.symm
    · have e := (encode_occurs b i (b.val i)).mpr ⟨rfl,hb⟩
      rw [← hab] at e
      exact ((encode_occurs a i _).mp e).1
  · have e := (encode_occurs a i (a.val i)).mpr ⟨rfl,ha⟩
    rw [hab] at e
    exact ((encode_occurs b i _).mp e).1.symm

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
