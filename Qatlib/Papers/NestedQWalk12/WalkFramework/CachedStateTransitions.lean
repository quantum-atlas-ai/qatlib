/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

/-!
# Coherent transitions of a nested walk cache

The outer mark is the existence of a marked inner vertex. The cached
inner amplitudes are independent of the outer label. A reversible
outer move updates the data at each inner vertex in place and
preserves those amplitudes, so the next checking phase can reuse the
same inner superposition. This is the finite basis-data transition
used in the two-level framework of [JefferyKothariMagniez2013].
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.NestedQWalk12.WalkFramework

/-- Outer vertex, inner vertex, cached datum, and a coherent answer bit. -/
abbrev CacheRegister (U V D : Type*) := U × V × D × Bool

variable {U V D : Type*} [DecidableEq D]

/-- An outer vertex is marked precisely when its inner marked set is nonempty. -/
def outerMark [Fintype V] (mark : U → V → Bool) (u : U) : Bool :=
  decide (∃ v, mark u v = true)

/-- The computed mark agrees with existential inner membership. -/
theorem outerMark_true_iff [Fintype V] (mark : U → V → Bool) (u : U) :
    outerMark mark u = true ↔ ∃ v, mark u v = true := by
  simp [outerMark]

/-- The cached vector. The common inner amplitudes may be taken to be
the square roots of the inner walk's stationary probabilities. -/
def cacheState (π : V → ℂ) (data : U → V → D) (α : U → ℂ)
    (answer : U → Bool) : CacheRegister U V D → ℂ :=
  fun x => if x.2.2.1 = data x.1 x.2.1 ∧ x.2.2.2 = answer x.1 then
    α x.1 * π x.2.1 else 0

omit [DecidableEq D] in
/-- The reversible update changes the outer label and its local datum,
while retaining the inner label and the answer bit. -/
def cachePermutation (p : Equiv.Perm U) (move : U → V → Equiv.Perm D) :
    Equiv.Perm (CacheRegister U V D) where
  toFun x := (p x.1, x.2.1, move x.1 x.2.1 x.2.2.1, x.2.2.2)
  invFun x := (p.symm x.1, x.2.1, (move (p.symm x.1) x.2.1).symm x.2.2.1, x.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype U] [Fintype V] [Fintype D] [DecidableEq U] [DecidableEq V]

/-- Gate for an outer update of the coherent cache. -/
def cacheUpdate (p : Equiv.Perm U) (move : U → V → Equiv.Perm D) :
    Matrix (CacheRegister U V D) (CacheRegister U V D) ℂ :=
  Equiv.Perm.permMatrix ℂ (cachePermutation p move).symm

/-- The update gate is unitary on the full register, including
off-cache data and both values of the answer bit. -/
theorem cache_update_unitary (p : Equiv.Perm U) (move : U → V → Equiv.Perm D) :
    cacheUpdate p move ∈ Matrix.unitaryGroup (CacheRegister U V D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cacheUpdate,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- Routing each source datum to its destination produces the exact
updated cache on the entire coherent outer superposition. -/
theorem cache_update_state (p : Equiv.Perm U) (move : U → V → Equiv.Perm D)
    (π : V → ℂ) (data : U → V → D) (α : U → ℂ) (answer : U → Bool)
    (hmove : ∀ u v, move u v (data u v) = data (p u) v) :
    cacheUpdate p move *ᵥ cacheState π data α answer =
      cacheState π data (α ∘ p.symm) (answer ∘ p.symm) := by
  rw [cacheUpdate, Matrix.permMatrix_mulVec]
  funext x
  have hm : move (p.symm x.1) x.2.1 (data (p.symm x.1) x.2.1) = data x.1 x.2.1 := by
    simpa only [Equiv.apply_symm_apply] using hmove (p.symm x.1) x.2.1
  simp [cachePermutation, cacheState, Equiv.symm_apply_eq, hm]

end Qatlib.Papers.NestedQWalk12.WalkFramework
