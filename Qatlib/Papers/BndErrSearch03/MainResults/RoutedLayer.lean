/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.VerifierWords

@[expose] public section

/-!
# Reversible routing of a leaf bit

In the query model of [HoyerMoscaDeWolf2003, pp. 3, 8], one can
coherently select a leaf address from the current computational basis
label. A routed permutation reads one bit, acts within the fiber of
that address, then permits the read to be undone.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {L R S T : Type} [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- A reversible conditional permutation. The address must be unchanged
by the permutation so the input bit can be uncomputed. -/
structure Layer (L R : Type) where
  /-- Which input bit to read at each basis label. -/
  addr : R → L
  /-- Permutation applied when the addressed bit is true. -/
  flip : R → R
  /-- The permutation is its own inverse. -/
  inv : Function.Involutive flip
  /-- Both ends of each transposition have the same address. -/
  stable : ∀ r, addr (flip r) = addr r

namespace Layer

variable (B : Layer L R)

/-- A bit-controlled involution of the basis labels. -/
def act (x : L → Bool) (r : R) : R := if x (B.addr r) then B.flip r else r

omit [Fintype R] [DecidableEq R] in
/-- A routed conditional permutation is involutive on every input. -/
theorem involutive (x : L → Bool) : Function.Involutive (B.act x) := by
  intro r
  cases h : x (B.addr r) <;> simp [act, h, B.stable, B.inv r]

/-- The corresponding gate, acting on arbitrary superpositions. -/
def gate (x : L → Bool) : Gate R := permMatrix (B.act x)

/-- Every routed gate is unitary. -/
theorem unitary (x : L → Bool) : B.gate x ∈ unitaryGroup R ℂ :=
  permMatrix_unitary (B.involutive x)

omit [Fintype R] in
/-- Reversing this gate applies the same operation. -/
theorem reverse (x : L → Bool) : (B.gate x)ᴴ = B.gate x :=
  permMatrix_conjTranspose (B.involutive x)

/-- Left multiplication by the routed gate selects a row based only
on the designated input bit. -/
theorem row (x : L → Bool) (U : Gate R) (r z : R) :
    (B.gate x * U) r z = U (B.act x r) z := by
  rw [← applyGate_eq_mulVec_ket (B.gate x * U) z r, applyGate_mul, gate,
    applyGate_permMatrix (B.involutive x), applyGate_eq_mulVec_ket]

/-- A layer suitable for padding a shorter branch to a common length. -/
def idle (i : L) (R : Type) : Layer L R := ⟨fun _ => i, id, fun _ => rfl, fun _ => rfl⟩

omit [Fintype R] in
/-- The dummy layer leaves the whole register unchanged. -/
theorem idle_gate (i : L) (x : L → Bool) : (idle i R).gate x = 1 := by
  ext r z
  cases h : x i <;> simp [gate, permMatrix, act, idle, h, Matrix.one_apply]

end Layer

/-- A query algorithm in normal form, consisting of q routed layers
separated by input-independent unitaries, with an initial free gate. -/
def Routes (q : ℕ) (U : (L → Bool) → Gate R) : Prop :=
  match q with
  | 0 => ∃ A : Gate R, A ∈ unitaryGroup R ℂ ∧ ∀ x, U x = A
  | n+1 => ∃ (A : Gate R) (B : Layer L R) (D : (L → Bool) → Gate R),
      A ∈ unitaryGroup R ℂ ∧ Routes n D ∧ ∀ x, U x = A * B.gate x * D x

namespace Routes

variable {U D : (L → Bool) → Gate R} {q n : ℕ}

/-- A fixed unitary uses zero input layers. -/
theorem free (A : Gate R) (ha : A ∈ unitaryGroup R ℂ) :
    Routes 0 (fun _ : L → Bool => A) :=
  ⟨A, ha, fun _ => rfl⟩

/-- A routed conditional permutation costs one layer. -/
theorem single (B : Layer L R) : Routes 1 B.gate := by
  refine ⟨1, B, fun _ => 1, (unitaryGroup _ ℂ).one_mem, free _ (unitaryGroup _ ℂ).one_mem,
    fun _ => ?_⟩
  rw [one_mul, mul_one]

/-- The normal form certifies unitarity on all basis states. -/
theorem unitary (h : Routes q U) (x : L → Bool) : U x ∈ unitaryGroup R ℂ := by
  induction q generalizing U with
  | zero =>
    obtain ⟨A, ha, he⟩ := h
    rwa [he]
  | succ n ih =>
    obtain ⟨A, B, D, ha, hd, he⟩ := h
    rw [he]
    exact (unitaryGroup _ ℂ).mul_mem
      ((unitaryGroup _ ℂ).mul_mem ha (B.unitary x)) (ih hd)

/-- Composing algorithms concatenates their lists of layers. -/
theorem mul (h : Routes q U) (d : Routes n D) :
    Routes (q+n) (fun x => U x * D x) := by
  induction q generalizing U with
  | zero =>
    obtain ⟨A, ha, he⟩ := h
    rw [zero_add]
    cases n with
    | zero =>
      obtain ⟨C, hc, he'⟩ := d
      exact ⟨A * C, (unitaryGroup _ ℂ).mul_mem ha hc, fun x => by simp only [he, he']⟩
    | succ n =>
      obtain ⟨C, B, E, hc, hE, he'⟩ := d
      exact ⟨A * C, B, E, (unitaryGroup _ ℂ).mul_mem ha hc, hE,
        fun x => by simp only [he, he', Matrix.mul_assoc]⟩
  | succ k ih =>
    obtain ⟨A, B, E, ha, hE, he⟩ := h
    rw [Nat.succ_add]
    exact ⟨A, B, fun x => E x * D x, ha, ih hE, fun x => by simp only [he, Matrix.mul_assoc]⟩

/-- Adjoint circuits reverse the layers without increasing their cost. -/
theorem adjoint (h : Routes q U) : Routes q (fun x => (U x)ᴴ) := by
  induction q generalizing U with
  | zero =>
    obtain ⟨A, ha, he⟩ := h
    exact ⟨Aᴴ, Unitary.star_mem ha, fun x => by simp only [he]⟩
  | succ n ih =>
    obtain ⟨A, B, E, ha, hE, he⟩ := h
    have hc : Routes 0 (fun _ : L → Bool => Aᴴ) := free _ (Unitary.star_mem ha)
    have hu := (ih hE).mul ((single B).mul hc)
    simp only [he, conjTranspose_mul, B.reverse]
    exact hu

/-- Pad with identity layers so different branches pay the maximum length. -/
theorem pad (i : L) (h : Routes q U) (hle : q ≤ n) : Routes n U := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have ha := ih.mul (single (Layer.idle i R))
    simpa only [Layer.idle_gate, mul_one] using ha

end Routes

end Qatlib.Papers.BndErrSearch03.MainResults.Search
