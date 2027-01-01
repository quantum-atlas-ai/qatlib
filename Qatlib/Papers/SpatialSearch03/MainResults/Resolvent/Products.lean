/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Bandwidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequency growth under products and powers

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

variable {k l : ℕ} {f g : Torus d → ℂ}

theorem Limited.sub (h : Limited k f) (h' : Limited k g) :
    Limited k (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Limited.tone_mul (m : Fin d → ℤ) (hm : ∀ j, (m j).natAbs ≤ k) (h : Limited l g) :
    Limited (k+l) (fun z => mon m z * g z) := by
  induction h with
  | @tone p hp =>
    simp_rw [← mon_add]
    exact .tone fun j => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hm j) (hp j))
  | scale a _ ih =>
    simp_rw [mul_left_comm _ a]
    exact ih.scale a
  | add _ _ ih1 ih2 =>
    simp_rw [mul_add]
    exact ih1.add ih2

theorem Limited.mul (h1 : Limited k f) (h2 : Limited l g) :
    Limited (k+l) (fun z => f z * g z) := by
  induction h1 with
  | tone h => exact h2.tone_mul _ h
  | scale a _ ih =>
    simp_rw [mul_assoc]
    exact ih.scale a
  | add _ _ ih1 ih2 =>
    simp_rw [add_mul]
    exact ih1.add ih2

theorem Limited.pow (h : Limited k f) (r : ℕ) :
    Limited (k*r) (fun z => f z ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero]
    exact limited_const _ _
  | succ r ih =>
    simp_rw [pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem limited_sum {ι : Type} (s : Finset ι) (v : ι → Torus d → ℂ)
    (h : ∀ i ∈ s, Limited k (v i)) :
    Limited k (fun z => ∑ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact limited_const _ _
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
