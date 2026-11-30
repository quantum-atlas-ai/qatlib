/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.NestedWalks.WalkFramework.CoherentCacheSearch

/-!
# Cached walk framework consumer

A reversible two-state walk relaxes to its uniform law. A two-level cache has
nonzero mass on two different database outcomes and supports a reversible
update that exchanges which outer branch accepts.
-/

namespace QatlibTests.NestedWalksCachedFramework

open Qatlib.Concepts.NestedWalks.WalkFramework
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

private noncomputable def halves : FiniteLaw Bool where
  mass := fun _ => 1 / 2
  nonneg := by intro b; norm_num
  total := by norm_num [Fintype.sum_bool]

private noncomputable def kernel : ReversibleKernel Bool where
  step := fun _ _ => 1 / 2
  stochastic := ⟨by intro a b; norm_num, by intro a; norm_num [Fintype.sum_bool]⟩
  law := halves
  positive := by intro a; norm_num [halves]
  balance := by intro a b; rfl

/-- Every transition is accessible in one step, including both self loops. -/
private theorem kernel_ergodic : kernel.IsErgodic := by
  refine ⟨1, by decide, fun a b => ?_⟩
  norm_num [pow_one, kernel]

/-- The projection onto the uniform direction is already reached after one step. -/
private theorem kernel_gap : kernel.absoluteGap = 1 := by
  have h : kernel.discriminant = kernel.stationaryProjector := by
    ext a b
    change Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = Real.sqrt (1 / 2) * Real.sqrt (1 / 2)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp [ReversibleKernel.absoluteGap, h]

/-- The geometric bound specializes to exact relaxation in every positive round. -/
private theorem kernel_exact_mixing (n : ℕ) :
    kernel.discriminant ^ (n + 1) = kernel.stationaryProjector := by
  have h := kernel.mixing_bound n
  rw [kernel_gap, sub_self, zero_pow (Nat.succ_ne_zero n)] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private noncomputable def leaf (b : Bool) : CacheTree Bool Bool 0 :=
  .leaf (Ket b) (normalized_ket b)

private noncomputable def inner (a : Bool) : CacheTree Bool Bool 1 :=
  .node halves (fun _ => leaf a)

private noncomputable def cache : CacheTree Bool Bool 2 := .node halves inner

private noncomputable def flippedCache : CacheTree Bool Bool 2 :=
  .node halves (fun a => inner (!a))

private def flipDatabase : CacheUpdate Bool Bool 2 :=
  .node (Equiv.refl Bool) (fun _ =>
    .node (Equiv.refl Bool) (fun _ => .leaf (Equiv.swap false true)))

/-- Two-level setup prepares a unit state with one marked and one unmarked outer branch. -/
private theorem two_level_witness :
    Normalized cache.state ∧
    (inner true).Marked (· = true) ∧ ¬ (inner false).Marked (· = true) := by
  refine ⟨cache.normalized_state, ?_, ?_⟩
  · refine ⟨false, by norm_num [halves], true, rfl, ?_⟩
    simp [Ket]
  · rintro ⟨a, _, b, hb, h⟩
    subst b
    exact h (by simp [Ket])

/-- The marked branch has probability one half in the actual loaded cache. -/
private theorem marked_branch_mass :
    ∑ i : CacheIndex Bool Bool 1, ‖cache.state (true, i)‖ ^ 2 = 1 / 2 :=
  CacheTree.node_marginal halves inner true

/-- A unitary on the concrete two-level register prepares the cache from a single basis state. -/
private theorem two_level_preparation :
    ApplyGate (prepareCache cache (false, false, false)) (Ket (false, false, false)) =
      cache.state :=
  (prepare_cache_correct cache (false, false, false)).2

/-- The update coherently flips the terminal database on both inner branches. -/
private theorem two_level_update :
    cache.state ∘ flipDatabase.permutation.symm = flippedCache.state := by
  apply CacheUpdate.update_state
  change (_ ∧ ∀ a : Bool, _ ∧ ∀ b : Bool, ∀ i : Bool, _)
  refine ⟨fun _ => rfl, fun a => ⟨fun _ => rfl, fun b i => ?_⟩⟩
  cases a <;> cases i <;> simp [Ket]

/-- With one branch marked, a perfect coherent inner check phases that branch while
preserving the cache, with zero Euclidean error. -/
private theorem two_level_coherent_check :
    checkCachedNode halves inner (fun _ => LinearIsometryEquiv.refl ℂ _)
      (fun a _ => a = true) = idealCachedMark halves inner (· = true) := by
  have h := cached_node_phase_error halves inner (· = true)
    (fun _ => LinearIsometryEquiv.refl ℂ _) (fun a _ => a = true) 0 (le_refl 0)
    (by
      intro a
      cases a
      · have hm := two_level_witness.2.2
        simp [hm]
      · have hm := two_level_witness.2.1
        simp [hm])
  rw [Real.sqrt_zero, mul_zero] at h
  exact sub_eq_zero.mp (WithLp.toLp_injective 2 (norm_le_zero_iff.mp h))

end QatlibTests.NestedWalksCachedFramework
