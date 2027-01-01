/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The continuum critical windows in four and higher dimensions

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix Claims
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

variable {γ B D g A : ℝ}

/-- Dimension and window constants, independent of the lattice size. -/
def windowCost (d : ℕ) (A : ℝ) := (A + 3 * budget d) * bound d

/-- For each fixed dimension above four, the continuum coupling admits a full
O(1/√N) window with the same orders for probability, time and total cost. -/
theorem high_window (d : ℕ) (hd : 4 < d) (A : ℝ) (ha : 0 ≤ A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ,
      |γ - continuum d| ≤ A * Real.sqrt (1 / (n : ℝ)^d) →
      Guarantee n d γ 1 (windowCost d A) (bound d) := by
  let b := A + 3 * budget d
  have hb : 0 ≤ b := by unfold b;linarith [budget_ge d]
  obtain ⟨n₀,hh⟩ := exists_nat_gt (max ((b*bound d)^2) (bound d * (b*bound d + 1)^2))
  refine ⟨max (d+2) n₀,?_⟩
  intro n hn inst γ h
  obtain ⟨hl,hu⟩ := max_le_iff.mp hn
  have hr := hh.le.trans (Nat.cast_le.mpr hu)
  exact high_finite (by omega) hd hb ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr)
    (near_continuum hd.le (by omega) le_rfl h)

/-- Four dimensions. The continuum O(√(log N/N)) window gives a common duration
Θ(√(N log N)), Θ(1/log N) probability and O(√N·log^(3/2) N) total time at any
fixed target error. No asymptotic ansatz on a pair of eigenstates is assumed. -/
theorem four_window (A : ℝ) (ha : 0 ≤ A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ,
      |γ - continuum 4| ≤ A * Real.sqrt (Real.log ((n : ℝ)^4) / (n : ℝ)^4) →
      Guarantee n 4 γ (Real.log ((n : ℝ)^4)) (windowCost 4 A) (bound 4) := by
  have hb : 0 ≤ A + 3 * budget 4 := by linarith [budget_ge 4]
  obtain ⟨n₀,hu⟩ := marginal_finite_center _ hb
  obtain ⟨n₁,h1⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨max 6 (max n₀ n₁),?_⟩
  intro n hn inst γ h
  have hr := h1.le.trans (Nat.cast_le.mpr (show n₁ ≤ n by omega))
  have he := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (NeZero.pos n))).mpr hr
  have hg : 1 ≤ Real.log ((n:ℝ)^4) := by rw [Real.log_pow,Nat.cast_ofNat];linarith
  exact hu n (by omega) γ (near_continuum le_rfl (by omega) hg h)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
