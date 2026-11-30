/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ClawFinding07.MainResults.Spectral.JohnsonSpectrum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The independent lazy Johnson walk

The walk of [ArvindMukhopadhyay2008], Section 3.1.1, stays with probability
one half in each coordinate and otherwise uses the normalized Johnson
adjacency. The transition on the product is the product of the coordinate
weights. Row normalization factors, and symmetry gives the column sums.
-/

@[expose] public section

namespace Qatlib.Papers.MultiMIT08.JohnsonWalk

open Qatlib.Papers.ClawFinding07.MainResults.Spectral
open scoped BigOperators Classical

/-- The half-lazy Johnson kernel of Section 3.1.1. -/
noncomputable def lazyKernel (k l : ℕ) (u v : JohnsonVertex k l) : ℝ :=
  ((if u = v then 1 else 0) + johnsonChain k l u v) / 2

/-- The independent, simultaneous walk on all polynomial coordinates. -/
noncomputable def productKernel (m k l : ℕ)
    (u v : Fin m → JohnsonVertex k l) : ℝ :=
  ∏ i, lazyKernel k l (u i) (v i)

/-- Each lazy step has a nonnegative transition weight. -/
theorem lazyKernel_nonneg {k l : ℕ} (h : l ≤ k) (u v : JohnsonVertex k l) :
    0 ≤ lazyKernel k l u v := by
  unfold lazyKernel
  exact div_nonneg (add_nonneg (by split <;> simp) (johnsonChain_nonneg k l h u v)) (by norm_num)

/-- The half-lazy kernel sums to one on every row. -/
theorem lazyKernel_rowsum {k l : ℕ} (hl : 0 < l) (hk : l < k) (u : JohnsonVertex k l) :
    (∑ v, lazyKernel k l u v) = 1 := by
  unfold lazyKernel
  rw [← Finset.sum_div, Finset.sum_add_distrib, johnsonChain_eq_johnsonNorm,
    johnsonNorm_rowsum hl hk]
  simp [eq_comm (a := u)]

/-- The simultaneous product walk is stochastic and symmetric, so uniform
mass is stationary. -/
theorem productKernel_uniform {m k l : ℕ} (hl : 0 < l) (hk : l < k) :
    (∀ u v, 0 ≤ productKernel m k l u v) ∧
    (∀ u, ∑ v, productKernel m k l u v = 1) ∧
    (∀ u v, productKernel m k l u v = productKernel m k l v u) ∧
    (∀ v, ∑ u, productKernel m k l u v = 1) := by
  have hr (u : Fin m → JohnsonVertex k l) : ∑ v, productKernel m k l u v = 1 := by
    unfold productKernel
    rw [← Fintype.prod_sum (fun i v => lazyKernel k l (u i) v)]
    simp [lazyKernel_rowsum hl hk]
  have hs (u v : Fin m → JohnsonVertex k l) :
      productKernel m k l u v = productKernel m k l v u := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [lazyKernel, eq_comm (a := u i), johnsonChain_symm k l (u i) (v i)]
  exact ⟨fun u v => Finset.prod_nonneg (fun i _ => lazyKernel_nonneg hk.le (u i) (v i)),
    hr, hs, fun v => (Finset.sum_congr rfl (fun u _ => hs u v)).trans (hr v)⟩

end Qatlib.Papers.MultiMIT08.JohnsonWalk
