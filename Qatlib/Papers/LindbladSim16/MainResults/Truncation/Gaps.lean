/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Position

@[expose] public section

/-!
# Encoding the runs of bypass symbols

The first gap starts at zero, and each subsequent gap starts after the
last occupied position. An unoccupied slot is a sentinel, corresponding
to the out-of-range value n in the paper.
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

theorem increasing {a : Small z n h} {i j : Fin h}
    {k l : Fin n} {x y : A} (hij : i < j)
    (hi : encode a i = some (k,x)) (hj : encode a j = some (l,y)) : k < l := by
  rw [encode] at hi hj
  split at hi
  next h₁ =>
    split at hj
    next h₂ =>
      have h₃ := congrArg Prod.fst (Option.some.inj hi)
      have h₄ := congrArg Prod.fst (Option.some.inj hj)
      dsimp only at h₃ h₄
      rw [← h₃,← h₄]
      exact (support a).orderEmbOfFin rfl |>.strictMono (show (⟨i.val,h₁⟩ : Fin _) <
        ⟨j.val,h₂⟩ from hij)
    next => contradiction
  next => contradiction

/-- Start index of the current run of bypass symbols. -/
def base (a : Small z n h) (i : Fin h) : ℕ :=
  if hi : i.val = 0 then 0 else
    match encode a ⟨i.val-1,by omega⟩ with
    | none => 0
    | some (k,_) => k.val+1

theorem base_le {a : Small z n h} {i : Fin h} {k : Fin n} {x : A}
    (hi : encode a i = some (k,x)) : base a i ≤ k.val := by
  rw [base]
  split
  · exact Nat.zero_le _
  next hn =>
    let j : Fin h := ⟨i.val-1,by omega⟩
    cases he : encode a j with
    | none => exact Nat.zero_le _
    | some p => exact increasing (show j < i by change i.val-1 < i.val; omega) he hi

/-- Slot contents are the gap to the next occupied position and its
full label, or the sentinel for an unused slot. -/
def gaps (a : Small z n h) (i : Fin h) : Option (Fin n × A) :=
  match encode a i with
  | none => none
  | some (k,x) => some (⟨k.val-base a i,by omega⟩,x)

private theorem slot {a b : Small z n h} {i : Fin h}
    (h₀ : base a i = base b i) (he : gaps a i = gaps b i) :
    encode a i = encode b i := by
  rw [gaps,gaps] at he
  cases ha : encode a i with
  | none =>
    cases hb : encode b i with
    | none => rfl
    | some p => simp [ha,hb] at he
  | some p =>
    rcases p with ⟨k,x⟩
    cases hb : encode b i with
    | none => simp [ha,hb] at he
    | some p =>
      rcases p with ⟨l,y⟩
      simp only [ha,hb,Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at he
      have hk := base_le ha
      have hl := base_le hb
      have e : k = l := Fin.ext (by omega)
      rw [e,he.2]

/-- Lossless gap encoding for all n,h, including zero and fewer than
h occupied positions. -/
theorem gaps_injective : Function.Injective (gaps (z := z) (n := n) (h := h)) := by
  intro a b hab
  apply encode_injective
  funext i
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => exact slot (by simp [base]) (congrFun hab _)
  | succ i ih =>
    refine slot ?_ (congrFun hab _)
    have he := ih (by omega)
    simp [base,he]

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
