/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Controlled

@[expose] public section

/-!
# Reversible verifier words with counted calls

The gates available in [HoyerMoscaDeWolf2003, pp. 3–5] are fixed
unitaries and indexed calls of the checker or its inverse. A batch
on fresh registers has the tensor-product matrix and is charged once
per copy. No fixed gate or control address may inspect the hidden input.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

/-- Indexed unitary tests, including their entire workspace. The hidden
instance x affects the gates alone. The initial record and readout are fixed. -/
structure Verifier (X I W : Type) [Fintype W] [DecidableEq W] where
  /-- Matrix of the checker for address i on instance x. -/
  gate : X → I → Gate W
  /-- Every checker is unitary, including on non-initial workspace states. -/
  unitary : ∀ x i, gate x i ∈ unitaryGroup W ℂ
  /-- Blank checker record. -/
  blank : W
  /-- Output bit of the checker, as a function of the record. -/
  answer : W → Bool

variable {X I W : Type} [Fintype W] [DecidableEq W]

/-- A finite verifier circuit, indexed by its actual matrix family and call count.
The batch primitive is coherent indexed lookup on separate fresh records. -/
inductive Uses (V : Verifier X I W) :
    {R : Type} → [Fintype R] → [DecidableEq R] → (X → Gate R) → ℕ → Prop where
  | free {R : Type} [Fintype R] [DecidableEq R] (U : Gate R) (h : U ∈ unitaryGroup R ℂ) :
      Uses V (fun _ => U) 0
  | lookup {R : Type} [Fintype R] [DecidableEq R] (a : R → I) :
      Uses V (fun x => controlledBlock (fun r => V.gate x (a r))) 1
  | batch {R : Type} [Fintype R] [DecidableEq R] (a : R → I) (m : ℕ) :
      Uses V (fun x => controlledBlock (fun r => parallelCheck m (V.gate x (a r)))) m
  | adjoint {R : Type} [Fintype R] [DecidableEq R] {U : X → Gate R} {q : ℕ} :
      Uses V U q → Uses V (fun x => (U x)ᴴ) q
  | mul {R : Type} [Fintype R] [DecidableEq R] {U T : X → Gate R} {p q : ℕ} :
      Uses V U p → Uses V T q → Uses V (fun x => U x * T x) (p + q)
  | tensor {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
      {U : X → Gate R} {T : X → Gate S} {p q : ℕ} :
      Uses V U p → Uses V T q → Uses V (fun x => TensorGate (U x) (T x)) (p + q)
  | copies {R : Type} [Fintype R] [DecidableEq R] {U : X → Gate R} {q : ℕ} (m : ℕ) :
      Uses V U q → Uses V (fun x => parallelCheck m (U x)) (m * q)

/-- All verifier words are unitary for every instance, even with entangled inputs. -/
theorem Uses.unitary {V : Verifier X I W} {R : Type} [Fintype R] [DecidableEq R]
    {U : X → Gate R} {q : ℕ} (h : Uses V U q) (x : X) : U x ∈ unitaryGroup R ℂ := by
  induction h with
  | free _ h => exact h
  | lookup a => exact select_unitary _ fun _ => V.unitary _ _
  | batch a m => exact select_unitary _ fun _ => parallel_check_unitary m _ (V.unitary _ _)
  | adjoint _ ih => exact Unitary.star_mem ih
  | mul _ _ ih ik => exact (unitaryGroup _ ℂ).mul_mem ih ik
  | tensor _ _ ih ik => exact tensorGate_unitary ih ik
  | copies m _ ih => exact parallel_check_unitary m _ ih

end Qatlib.Papers.BndErrSearch03.MainResults.Search
