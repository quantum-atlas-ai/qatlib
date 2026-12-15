/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm

@[expose] public section

/-!
# Clean-reset oracle blocks by compute, copy, and uncompute

A reversible oracle block is a word of permutation gates. On the oracle register, which pairs
the address and answer wires with a scratch bit and an ancilla register, a Boolean XOR oracle is
realised cleanly when, from a reset scratch register, it flips the answer bit by the oracle
value and returns every scratch wire to its reset value.

The compute–copy–uncompute construction turns any reversible computation of the oracle function
with clean ancilla into such a block: compute into the scratch bit, copy the scratch bit into
the answer bit, then run the computation backwards. At the state level, a bijection that
realises the oracle on reset scratch states acts on `φ ⊗ |reset⟩` exactly as the public bit
oracle acts on `φ`.

## Main statements

* `run_permWord`: a word of permutation gates runs as the permutation matrix of its composite
  bijection.
* `bennett_apply`: the compute–copy–uncompute block realises the XOR oracle with a reset
  scratch register.
* `clean_oracle_run`: a clean oracle bijection acts on a reset scratch factor as the public
  bit oracle.

## Boundary

The construction is stated for reversible computations given as bijections; how a particular
Boolean function is synthesised into reversible gates is not treated here.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.CircuitLang.WirePerm (permComp permId permBijAct)

namespace Qatlib.Concepts.GateArtifacts.CleanReset

variable {I : Type*}

/-- A word of permutation gates: every step is the permutation matrix of a bijection. -/
def permWord [DecidableEq I] (es : List (I ≃ I)) : Circuit I :=
  es.map (fun e => Step.gate (permMatrix e))

/-- Realizing one more permutation gate prepends it. -/
theorem permWord_cons [DecidableEq I] (e : I ≃ I) (es : List (I ≃ I)) :
    permWord (e :: es) = Step.gate (permMatrix e) :: permWord es := rfl

/-- The composite bijection of a word of permutation gates, in execution order. -/
def wordPerm : List (I ≃ I) → (I ≃ I)
  | [] => Equiv.refl I
  | e :: es => e.trans (wordPerm es)

/-- The matrix product of two permutation gates is the permutation gate of the word that runs
the right factor first. -/
theorem permMatrix_mul_eq_trans [Fintype I] [DecidableEq I] (σ τ : I ≃ I) :
    permMatrix σ * permMatrix τ = permMatrix (τ.trans σ) := by
  rw [permComp, Equiv.coe_trans]

/-- A word of permutation gates runs as the permutation matrix of its composite bijection. -/
theorem run_permWord [Fintype I] [DecidableEq I] (oracle : Matrix I I ℂ) (es : List (I ≃ I))
    (ψ : QState I) :
    Run oracle (permWord es) ψ = ApplyGate (permMatrix (wordPerm es)) ψ := by
  induction es generalizing ψ with
  | nil =>
      have h1 : permMatrix (Equiv.refl I) = (1 : Matrix I I ℂ) := permId
      show Run oracle ([] : Circuit I) ψ = ApplyGate (permMatrix (Equiv.refl I)) ψ
      rw [run_nil, h1, applyGate_one]
  | cons e es ih =>
      rw [permWord_cons, wordPerm, run_gate, ih, ← applyGate_mul, permMatrix_mul_eq_trans]

/-- The composite of an appended word runs its first part, then its second part. -/
theorem wordPerm_append (xs ys : List (I ≃ I)) :
    wordPerm (xs ++ ys) = (wordPerm xs).trans (wordPerm ys) := by
  induction xs with
  | nil => simp [wordPerm]
  | cons e xs ih => simp only [List.cons_append, wordPerm, ih, Equiv.trans_assoc]

/-- The composite of a single-gate word is the gate. -/
theorem wordPerm_singleton (e : I ≃ I) : wordPerm [e] = e := by simp [wordPerm]

/-- Compute register: an address, a scratch output bit, and an ancilla register. -/
abbrev CompReg (A Anc : Type*) := A × Bool × Anc

/-- Oracle register: the address–answer pair, the scratch output bit, and the ancilla. -/
abbrev OraReg (A Anc : Type*) := (A × Bool) × (Bool × Anc)

/-- The forward map of a computation lifted to the oracle register: the computation acts on
the address, scratch bit and ancilla, and the answer bit is returned unchanged. -/
def liftCompFun {A Anc : Type*} (σ : CompReg A Anc ≃ CompReg A Anc) :
    OraReg A Anc → OraReg A Anc
  | ((x, b), (s, a)) =>
      (((σ (x, s, a)).1, b), ((σ (x, s, a)).2.1, (σ (x, s, a)).2.2))

/-- Extend a reversible computation of the compute register to the oracle register, leaving the
answer bit untouched. -/
def liftComp {A Anc : Type*} (σ : CompReg A Anc ≃ CompReg A Anc) :
    OraReg A Anc ≃ OraReg A Anc where
  toFun := liftCompFun σ
  invFun := liftCompFun σ.symm
  left_inv u := by
    rcases u with ⟨⟨x, b⟩, s, a⟩
    show liftCompFun σ.symm (((σ (x, s, a)).1, b),
      ((σ (x, s, a)).2.1, (σ (x, s, a)).2.2)) = _
    rcases hσ : σ (x, s, a) with ⟨y, s', a'⟩
    have hinv : σ.symm (y, s', a') = (x, s, a) := by
      rw [← hσ, Equiv.symm_apply_apply]
    rw [show liftCompFun σ.symm ((y, b), (s', a')) =
      (((σ.symm (y, s', a')).1, b),
        ((σ.symm (y, s', a')).2.1, (σ.symm (y, s', a')).2.2)) from rfl]
    rw [hinv]
  right_inv u := by
    rcases u with ⟨⟨x, b⟩, s, a⟩
    show liftCompFun σ (((σ.symm (x, s, a)).1, b),
      ((σ.symm (x, s, a)).2.1, (σ.symm (x, s, a)).2.2)) = _
    rcases hσ : σ.symm (x, s, a) with ⟨y, s', a'⟩
    have hinv : σ (y, s', a') = (x, s, a) := by
      rw [← hσ, Equiv.apply_symm_apply]
    rw [show liftCompFun σ ((y, b), (s', a')) =
      (((σ (y, s', a')).1, b),
        ((σ (y, s', a')).2.1, (σ (y, s', a')).2.2)) from rfl]
    rw [hinv]

/-- Pointwise form of the lifted computation. -/
theorem liftComp_apply {A Anc : Type*} (σ : CompReg A Anc ≃ CompReg A Anc) (x : A) (b s : Bool)
    (a : Anc) :
    liftComp σ ((x, b), (s, a)) =
      (((σ (x, s, a)).1, b), ((σ (x, s, a)).2.1, (σ (x, s, a)).2.2)) := rfl

/-- Lifting respects composition. -/
theorem liftComp_comp {A Anc : Type*} (σ τ : CompReg A Anc ≃ CompReg A Anc) :
    liftComp (σ.trans τ) = (liftComp σ).trans (liftComp τ) := by
  refine Equiv.ext (fun u => ?_)
  rcases u with ⟨⟨x, b⟩, s, a⟩
  rfl

/-- Copy the scratch output bit into the answer bit with a CNOT. -/
def copyStep (A Anc : Type*) : OraReg A Anc ≃ OraReg A Anc where
  toFun u := ((u.1.1, u.1.2 ^^ u.2.1), u.2)
  invFun u := ((u.1.1, u.1.2 ^^ u.2.1), u.2)
  left_inv u := by
    rcases u with ⟨⟨x, b⟩, s, a⟩
    simp
  right_inv u := by
    rcases u with ⟨⟨x, b⟩, s, a⟩
    simp

/-- A reversible computation computes `f` with clean ancilla when, started from the reset
scratch bit and the reset ancilla value `z`, it returns `f x` in the scratch bit and restores
both the address and every ancilla. -/
def ComputesClean {A Anc : Type*} (σ : CompReg A Anc ≃ CompReg A Anc) (f : A → Bool) (z : Anc) :
    Prop := ∀ x : A, σ (x, false, z) = (x, f x, z)

/-- Compute, copy, uncompute: the reversible block realising a Boolean XOR oracle from a clean
reversible computation of the oracle function. -/
def bennett {A Anc : Type*} (σ : CompReg A Anc ≃ CompReg A Anc) : OraReg A Anc ≃ OraReg A Anc :=
  ((liftComp σ).trans (copyStep A Anc)).trans (liftComp σ.symm)

/-- From a reset scratch register, the compute–copy–uncompute block flips the answer bit by the
oracle value and returns the scratch register to its reset value. -/
theorem bennett_apply {A Anc : Type*} {σ : CompReg A Anc ≃ CompReg A Anc} {f : A → Bool} {z : Anc}
    (hσ : ComputesClean σ f z) (x : A) (b : Bool) :
    bennett σ ((x, b), (false, z)) = ((x, b ^^ f x), (false, z)) := by
  have h1 : liftComp σ ((x, b), (false, z)) = ((x, b), (f x, z)) := by
    rw [liftComp_apply, hσ x]
  have hinv : σ.symm (x, f x, z) = (x, false, z) := by
    rw [← hσ x, Equiv.symm_apply_apply]
  show liftComp σ.symm (copyStep A Anc (liftComp σ ((x, b), (false, z)))) = _
  rw [h1]
  rw [show copyStep A Anc ((x, b), (f x, z)) = ((x, b ^^ f x), (f x, z)) from rfl]
  rw [liftComp_apply, hinv]

/-- A bijection that realises a Boolean oracle on reset scratch states acts on `φ ⊗ |reset⟩`
exactly as the public bit oracle acts on `φ`; the reset factor is returned unchanged. -/
theorem clean_oracle_run {A Anc : Type*} [Fintype A] [DecidableEq A] [Fintype Anc] [DecidableEq Anc]
    (e : OraReg A Anc ≃ OraReg A Anc) (f : A → Bool) (z : Anc)
    (h : ∀ (x : A) (b : Bool), e ((x, b), (false, z)) = ((x, b ^^ f x), (false, z)))
    (φ : QState (A × Bool)) :
    ApplyGate (permMatrix e) (TensorState φ (Ket (false, z))) =
      TensorState (ApplyGate (BitOracleOn f) φ) (Ket (false, z)) := by
  funext u
  rw [permBijAct]
  rcases u with ⟨⟨x, b⟩, s, a⟩
  by_cases hz : s = false ∧ a = z
  · rcases hz with ⟨hs, ha⟩
    cases hs
    have ha' : z = a := ha.symm
    subst ha'
    have he : e ((x, b ^^ f x), (false, z)) = ((x, b), (false, z)) := by
      rw [h x (b ^^ f x)]
      simp
    have hs : e.symm ((x, b), (false, z)) = ((x, b ^^ f x), (false, z)) := by
      have h2 := congrArg e.symm he
      rw [Equiv.symm_apply_apply] at h2
      exact h2.symm
    rw [hs]
    simp [TensorState, Qatlib.Foundations.PureStateMath.Ket, applyGate_bitOracleOn, BitFlip]
  · have hne : ¬ ((s, a) = ((false, z) : Bool × Anc)) := by
      intro hc
      exact hz ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
    rcases hpre : e.symm ((x, b), (s, a)) with ⟨p, ⟨s', a'⟩⟩
    have hne' : ¬ ((s', a') = ((false, z) : Bool × Anc)) := by
      intro hc
      apply hne
      have h1 : e (e.symm ((x, b), (s, a))) = ((x, b), (s, a)) := Equiv.apply_symm_apply _ _
      have hp : e (p, (false, z)) = ((p.1, p.2 ^^ f p.1), (false, z)) := h p.1 p.2
      rw [hpre, hc, hp] at h1
      exact (congrArg Prod.snd h1).symm
    simp only [TensorState, Qatlib.Foundations.PureStateMath.Ket, ite_eq_right hne,
      ite_eq_right hne', mul_zero]

end Qatlib.Concepts.GateArtifacts.CleanReset
