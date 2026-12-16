/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common

@[expose] public section

/-!
# Fourier transform on products of finite cyclic groups

Existing declaration names are preserved for downstream use.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators
open Finset

namespace Qatlib.Papers.ExactSimon97.MainResults

/-- The product of cyclic groups `ZMod (m i)` indexed by `Fin n`. -/
abbrev AbGroup (n : ℕ) (m : Fin n → ℕ) : Type := (i : Fin n) → ZMod (m i)

/-- The product of standard additive character values on the coordinate products of two group
elements. -/
noncomputable def charPair {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (g h : AbGroup n m) : ℂ :=
  ∏ i, @ZMod.stdAddChar (m i) (hnz i) (g i * h i)

/-- The character pairing turns addition in its first argument into multiplication. -/
lemma charPair_add_left {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (g g' h : AbGroup n m) :
    charPair (m := m) (g + g') h = charPair (m := m) g h * charPair (m := m) g' h := by
  simp only [charPair, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- The character pairing turns addition in its second argument into multiplication. -/
lemma charPair_add_right {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (g h h' : AbGroup n m) :
    charPair (m := m) g (h + h') = charPair (m := m) g h * charPair (m := m) g h' := by
  simp only [charPair, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Negating the second argument inverts the character pairing. -/
lemma charPair_neg_right {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (g h : AbGroup n m) :
    charPair (m := m) g (-h) = (charPair (m := m) g h)⁻¹ := by
  simp only [charPair, Pi.neg_apply, mul_neg, AddChar.map_neg_eq_inv, Finset.prod_inv_distrib]

/-- The character pairing is symmetric in its two arguments. -/
lemma charPair_comm {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (g h : AbGroup n m) : charPair (m := m) g h = charPair (m := m) h g := by
  simp only [charPair, mul_comm]

/-- The normalized Fourier transform defined by summing against the character pairing. -/
noncomputable def FG {n : ℕ} {m : Fin n → ℕ} [hnz : ∀ i, NeZero (m i)]
    (f : AbGroup n m → ℂ) : AbGroup n m → ℂ :=
  fun g => ((Real.sqrt (Fintype.card (AbGroup n m) : ℝ) : ℂ))⁻¹ *
    ∑ h, charPair (m := m) g h * f h

end Qatlib.Papers.ExactSimon97.MainResults
