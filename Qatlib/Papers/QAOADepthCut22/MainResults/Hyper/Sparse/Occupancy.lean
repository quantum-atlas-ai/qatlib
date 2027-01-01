/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Coverage
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Centered equality tests in a uniform allocation of sites

Exchange one coordinate with a fresh uniform draw. The resulting
cancellation works against every function ignoring that coordinate,
even if the function reads the other side of the equality test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- A single centered collision indicator. -/
def pair (x : I → V) (i j : I) := flag (x i = x j) - 1 / (Fintype.card V : ℝ)

/-- Exchanging one coordinate with an independent fresh draw. -/
def swapAt (i : I) : Equiv.Perm ((I → V) × V) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv z := by simp
  right_inv z := by simp

omit [DecidableEq V] in
/-- Replacing a site draw by a fresh independent one preserves the law. -/
theorem resample (i : I) (f : (I → V) → ℝ) :
    (𝔼 x, 𝔼 v, f (Function.update x i v)) = 𝔼 x, f x := by
  have h := Fintype.expect_equiv (swapAt (V := V) i)
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  have hp (g : (I → V) × V → ℝ) : (𝔼 z, g z) = 𝔼 x, 𝔼 v, g (x,v) := by
    simpa only [Finset.univ_product_univ] using
      Finset.expect_product Finset.univ Finset.univ g
  rw [hp,hp] at h
  simpa only [Fintype.expect_const] using h

omit [Nonempty V] in
/-- A single uniform site matches a given value with probability 1/n. -/
theorem hit (u : V) : (𝔼 v, flag (v = u)) = 1 / (Fintype.card V : ℝ) := by
  simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one]
    using entry ({u} : Finset V)

/-- A pair indicator is centered against every statistic that ignores
the first coordinate. -/
theorem kill {i j : I} (hij : i ≠ j) (g : (I → V) → ℝ)
    (hg : ∀ x v, g (Function.update x i v) = g x) :
    (𝔼 x, pair x i j * g x) = 0 := by
  rw [← resample i]
  have h (x : I → V) : (𝔼 v, pair (Function.update x i v) i j *
      g (Function.update x i v)) = 0 := by
    simp only [pair,Function.update_self,Function.update_of_ne (Ne.symm hij),hg]
    rw [← Finset.expect_mul,Finset.expect_sub_distrib,hit,Fintype.expect_const]
    ring
  simp only [h,Fintype.expect_const]

omit [Fintype I] [DecidableEq I] [Nonempty V] [DecidableEq V] in
/-- The order of the two sites in a collision test is irrelevant. -/
theorem pair_comm (x : I → V) (i j : I) : pair x i j = pair x j i := by
  rw [pair,pair,eq_comm (a := x i)]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
