/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Simulation

@[expose] public section

/-!
# Counting explicit row calls in the uncompressed implementation

One query means one use, forward or inverse, of the entire row circuit
including purifier preparation. The constructors specify the remaining
operations. In particular the elementary implementation cost of a row
or a reflection is not included in the query count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.BornBridge

/-- A derivation of a row-oracle count. The only non-wire primitives
other than row calls are a qubit preparation, two specified types of
reflection, and a global sign. -/
inductive Calls (W : Gate J D) : {A : Type} → Gate A D → ℕ → Prop
  | row : Calls W W 1
  | idle {A : Type} [DecidableEq A] : Calls W (1 : Gate A D) 0
  | qubit {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : Calls W (dilute D x) 0
  | input {A : Type} [Fintype A] [DecidableEq A] (z : A) :
      Calls W (ReflectionAbout (rangeProjector (encodingFiber (I := Fin D) z))) 0
  | test {A : Type} [DecidableEq A] (ok : A → Bool) :
      Calls W (ReflectionAbout (indicator D ok)) 0
  | sign {A : Type} {U : Gate A D} {k : ℕ} (e : Calls W U k) : Calls W (-U) k
  | reverse {A : Type} {U : Gate A D} {k : ℕ} (e : Calls W U k) : Calls W Uᴴ k
  | compose {A : Type} [Fintype A] {U V : Gate A D} {k l : ℕ}
      (e : Calls W U k) (f : Calls W V l) : Calls W (U*V) (k+l)
  | parallel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      {U : Gate A D} {V : Gate B D} {k l : ℕ}
      (e : Calls W U k) (f : Calls W V l) : Calls W (fresh U V) (k+l)
  | labels {A B : Type} (p : A ≃ B) {U : Gate A D} {k : ℕ}
      (e : Calls W U k) :
      Calls W (Matrix.reindex (Equiv.prodCongr p (Equiv.refl (Fin D)))
        (Equiv.prodCongr p (Equiv.refl (Fin D))) U) k

variable [Fintype A] [DecidableEq A]

theorem series_calls (W : Gate A D) (n : ℕ) : Calls W (series W n) n := by
  induction n with
  | zero => exact .idle
  | succ n ih =>
    have h := Calls.labels (Fin.consEquiv (fun _ : Fin (n+1) => A)) (Calls.parallel .row ih)
    rwa [Nat.add_comm 1 n] at h

theorem full_calls {W : Gate J D} {U : Gate A D} {k : ℕ} (e : Calls W U k)
    (z : A) (ok : A → Bool) : Calls W (full U z ok) (3*k) := by
  rw [show 3*k = k+0+k+0+k by omega]
  exact .sign (.compose (.compose (.compose (.compose e (.input z)) e.reverse) (.test ok)) e)

variable [Fintype J] [DecidableEq J]

/-- Three traversals of n successive row circuits per physical segment. -/
theorem segment_calls (R : Rows D J A) (j₀ : J) (z : A) {n : ℕ} (h : R.weight^n ≤ 4) :
    Calls (R.circuit j₀ z) (full (batch R j₀ z n) (initial j₀ z n) (success z n)) (3*n) :=
  full_calls (.parallel (series_calls _ _) (.qubit (dilution_nonneg R n) (dilution_le R h))) _ _

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
