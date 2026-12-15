/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Cyclic hidden reflection queries

The paired labels of [Lomont2004], §5.3.1, Eq. (81), turn a cyclic hidden reflection
into a hidden shift. They also give a dihedral oracle under Eq. (79), with the conversion
from `xⁿ y` to `DihedralGroup.sr (-n)` made explicit. Two additive queries evaluate each
paired label coherently on an arbitrary input state. The other three instructions are basis
permutations. This models the reductions independently of the cost of solving a resulting
hidden shift instance or decomposing the basis permutations into elementary gates.

[Source, p. 32](https://arxiv.org/pdf/quant-ph/0411037v1#page=32).
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery

namespace Qatlib.Papers.HiddenSubgrp04.MainResults

section PairedQueries

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [AddCommGroup R]

/-- The value oracle acts on the first of two response registers. -/
def firstResponseOracle (h : I → R) : Matrix (I × (R × R)) (I × (R × R)) ℂ :=
  AddOracle (fun x => (h x, 0))

/-- Route the address and the response registers between the two calls to the same oracle. -/
def pairedOracleWord (u v : Equiv.Perm I) : Circuit (I × (R × R)) :=
  [Step.gate (Equiv.Perm.permMatrix ℂ (Equiv.prodCongr u (Equiv.refl (R × R))).symm), Step.query,
    Step.gate (Equiv.Perm.permMatrix ℂ
      (Equiv.prodCongr (u.symm.trans v) (Equiv.prodComm R R)).symm), Step.query,
    Step.gate (Equiv.Perm.permMatrix ℂ (Equiv.prodCongr v.symm (Equiv.prodComm R R)).symm)]

omit [AddCommGroup R] in
/-- The amplitude at the output basis index was at its inverse image before routing. -/
private theorem apply_routing_permutation (e : Equiv.Perm (I × (R × R)))
    (ψ : QState (I × (R × R))) (p : I × (R × R)) :
    ApplyGate (Equiv.Perm.permMatrix ℂ e) ψ p = ψ (e p) := by
  simp [ApplyGate, Matrix.permMatrix_mulVec]

/-- Applying the paired word coherently adds both requested labels and restores the address.
The word contains exactly two queries and three permutation gates. -/
theorem paired_oracle_word_guarantee (h : I → R) (u v : Equiv.Perm I)
    (ψ : QState (I × (R × R))) :
    Run (firstResponseOracle h) (pairedOracleWord (R := R) u v) ψ =
      ApplyGate (AddOracle (fun x => (h (u x), h (v x)))) ψ ∧
    QueryCount (pairedOracleWord (R := R) u v) = 2 ∧
    GateCount (pairedOracleWord (R := R) u v) = 3 := by
  refine ⟨?_, rfl, rfl⟩
  funext p
  obtain ⟨x, y, z⟩ := p
  simp [pairedOracleWord, firstResponseOracle, apply_routing_permutation, applyGate_addOracle]

end PairedQueries

section CyclicReflection

variable {n : ℕ} {R : Type}

/-- The two labels of Eq. (81), in their original order on each branch. -/
def reflectionLabels (h : ZMod n → R) (branch : Bool) (x : ZMod n) : R × R :=
  if branch then (h x, h (x + 1)) else (h (-x), h (-x - 1))

/-- The first requested address, controlled by the branch of the paired label. -/
def firstReflectionAddress : Equiv.Perm (Bool × ZMod n) where
  toFun p := (p.1, if p.1 then p.2 else -p.2)
  invFun p := (p.1, if p.1 then p.2 else -p.2)
  left_inv := by rintro ⟨b, x⟩; cases b <;> simp
  right_inv := by rintro ⟨b, x⟩; cases b <;> simp

/-- The second requested address, controlled by the branch of the paired label. -/
def secondReflectionAddress : Equiv.Perm (Bool × ZMod n) where
  toFun p := (p.1, if p.1 then p.2 + 1 else -p.2 - 1)
  invFun p := (p.1, if p.1 then p.2 - 1 else -p.2 - 1)
  left_inv := by rintro ⟨b, x⟩; cases b <;> simp
  right_inv := by rintro ⟨b, x⟩; cases b <;> simp

/-- The two-query circuit implements the coherently selected paired labels of Eq. (81).
The input cyclic oracle leaves the branch qubit as a spectator. -/
theorem reflection_label_oracle_guarantee [NeZero n] [Fintype R] [DecidableEq R] [AddCommGroup R]
    (h : ZMod n → R) (ψ : QState ((Bool × ZMod n) × (R × R))) :
    let word := pairedOracleWord (R := R) (firstReflectionAddress (n := n)) secondReflectionAddress
    Run (firstResponseOracle (fun p : Bool × ZMod n => h p.2)) word ψ =
      ApplyGate (AddOracle (fun p : Bool × ZMod n => reflectionLabels h p.1 p.2)) ψ ∧
    QueryCount word = 2 ∧ GateCount word = 3 := by
  have hlabels : (fun p : Bool × ZMod n =>
      (h (firstReflectionAddress p).2, h (secondReflectionAddress p).2)) =
      fun p => reflectionLabels h p.1 p.2 := by
    funext p
    obtain ⟨b, x⟩ := p
    cases b <;> rfl
  simpa only [hlabels] using
    paired_oracle_word_guarantee (fun p : Bool × ZMod n => h p.2)
      firstReflectionAddress secondReflectionAddress ψ

/-- The paired labels are individually injective and related by the hidden shift `s`.
The hypothesis `2 ≠ 0` excludes the small moduli where ordered neighbors can have the same
pair of labels at distinct sites. -/
theorem reflection_labels_hide_shift (h : ZMod n → R) (s : ZMod n)
    (h2 : (2 : ZMod n) ≠ 0)
    (hide : ∀ x y, h x = h y ↔ y = x ∨ y = s - x) :
    Function.Injective (reflectionLabels h false) ∧
    Function.Injective (reflectionLabels h true) ∧
    ∀ x, reflectionLabels h false x = reflectionLabels h true (x + s) := by
  have hplus : Function.Injective (reflectionLabels h true) := by
    intro x y he
    have hfirst : h x = h y := congrArg Prod.fst he
    have hsecond : h (x + 1) = h (y + 1) := congrArg Prod.snd he
    rcases (hide x y).mp hfirst with e | e
    · exact e.symm
    · rcases (hide (x + 1) (y + 1)).mp hsecond with a | a
      · exact add_right_cancel a.symm
      · exfalso
        apply h2
        linear_combination a - e
  have hshift (x : ZMod n) : reflectionLabels h false x = reflectionLabels h true (x + s) := by
    change (h (-x), h (-x - 1)) = (h (x + s), h (x + s + 1))
    rw [Prod.mk.injEq]
    rw [hide, hide]
    exact ⟨Or.inr (by abel), Or.inr (by abel)⟩
  refine ⟨?_, hplus, hshift⟩
  intro x y he
  rw [hshift, hshift] at he
  exact add_right_cancel (hplus he)

open DihedralGroup

/-- Use the first label function on rotations and the second on `xⁿ y`. The exponent in the
latter branch is the negative of the index used by `DihedralGroup.sr`. -/
def dihedralLabels (f g : ZMod n → R) : DihedralGroup n → R
  | r x => f x
  | sr x => g (-x)

/-- If `f x = g (x + s)` with both label functions injective, their dihedral oracle separates
the left cosets of the subgroup generated by the reflection `sr (-s)`. -/
theorem dihedral_labels_separate_reflection (f g : ZMod n → R) (s : ZMod n)
    (hf : Function.Injective f) (hg : Function.Injective g) (shift : ∀ x, f x = g (x + s))
    (a b : DihedralGroup n) :
    dihedralLabels f g a = dihedralLabels f g b ↔ b = a ∨ b = a * sr (-s) := by
  cases a <;> cases b
  · simp [dihedralLabels, hf.eq_iff, eq_comm]
  · simp only [dihedralLabels, shift, hg.eq_iff, r_mul_sr, reduceCtorEq, false_or, sr.injEq]
    constructor <;> intro h <;> linear_combination h
  · simp only [dihedralLabels, shift, hg.eq_iff, sr_mul_sr, reduceCtorEq, false_or, r.injEq]
    constructor <;> intro h <;> linear_combination -h
  · simp only [dihedralLabels, hg.eq_iff, sr_mul_sr, reduceCtorEq, or_false, sr.injEq, neg_inj]
    exact eq_comm

/-- The branch bit and cyclic address enumerate the rotations and reflections of the dihedral
group. -/
def reflectionDihedralAddress : (Bool × ZMod n) ≃ DihedralGroup n where
  toFun p := if p.1 then sr (-p.2) else r p.2
  invFun
    | r x => (false, x)
    | sr x => (true, -x)
  left_inv := by rintro ⟨b, x⟩; cases b <;> simp
  right_inv := by rintro (x | x) <;> simp

/-- A cyclic reflection oracle supplies a coherent dihedral hidden-reflection oracle with two
queries per evaluation. The paired labels separate the cosets of `sr (-s)`, and the word's
branch bit labels rotations by `false` and reflections by `true` after the corresponding
address relabeling. -/
theorem cyclic_reflection_reduction [NeZero n] [Fintype R] [DecidableEq R] [AddCommGroup R]
    (h : ZMod n → R) (s : ZMod n) (h2 : (2 : ZMod n) ≠ 0)
    (hide : ∀ x y, h x = h y ↔ y = x ∨ y = s - x)
    (ψ : QState ((Bool × ZMod n) × (R × R))) :
    let label := dihedralLabels (reflectionLabels h false) (reflectionLabels h true)
    let word := pairedOracleWord (R := R) (firstReflectionAddress (n := n)) secondReflectionAddress
    (∀ a b, label a = label b ↔ b = a ∨ b = a * sr (-s)) ∧
    Run (firstResponseOracle (fun p : Bool × ZMod n => h p.2)) word ψ =
      ApplyGate (AddOracle (fun p => label (reflectionDihedralAddress p))) ψ ∧
    QueryCount word = 2 ∧ GateCount word = 3 := by
  dsimp only
  obtain ⟨hf, hg, shift⟩ := reflection_labels_hide_shift h s h2 hide
  refine ⟨dihedral_labels_separate_reflection _ _ s hf hg shift, ?_⟩
  have hlabels : (fun p : Bool × ZMod n => reflectionLabels h p.1 p.2) =
      fun p => dihedralLabels (reflectionLabels h false) (reflectionLabels h true)
        (reflectionDihedralAddress p) := by
    funext p
    obtain ⟨b, x⟩ := p
    cases b <;> simp [reflectionDihedralAddress, dihedralLabels]
  simpa only [hlabels] using reflection_label_oracle_guarantee h ψ

end CyclicReflection

end Qatlib.Papers.HiddenSubgrp04.MainResults
