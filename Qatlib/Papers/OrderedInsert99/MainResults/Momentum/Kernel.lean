/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.InvariantDefs
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiSpectralHelpers
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiPolynomialTransitionKernelTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Fourier kernel on equal and opposite momentum parities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}


variable [NeZero n]

omit [NeZero n] in
theorem root_ne (l : Idx n) : tiMomentumRoot n l ≠ 0 := by
  unfold tiMomentumRoot primRoot
  exact zpow_ne_zero _ (Complex.exp_ne_zero _)

/-- Ratio of the momenta used to change parity bases. -/
def ratio (p q : Idx n) : ℂ := tiMomentumRoot n p / tiMomentumRoot n q

/-- Normalized overlap of the two length-n Fourier columns. -/
def overlap (p q : Idx n) : ℂ := (∑ i : Fin n, ratio p q ^ i.val) / n

theorem same_root (p q : Idx n) (h : p.val % 2 = q.val % 2) :
    ratio p q ^ n = 1 := by
  rw [ratio, div_pow, ti_momentum_root_parity, ti_momentum_root_parity,
    neg_one_pow_eq_pow_mod_two p.val, neg_one_pow_eq_pow_mod_two q.val, h, div_self]
  exact pow_ne_zero _ (by norm_num)

theorem opposite_root (p q : Idx n) (h : p.val % 2 ≠ q.val % 2) :
    ratio p q ^ n = -1 := by
  rw [ratio, div_pow, ti_momentum_root_parity, ti_momentum_root_parity,
    neg_one_pow_eq_pow_mod_two p.val, neg_one_pow_eq_pow_mod_two q.val]
  rcases (by omega : p.val%2 = 1 ∧ q.val%2 = 0 ∨ p.val%2 = 0 ∧ q.val%2 = 1) with
    ⟨hp,hq⟩|⟨hp,hq⟩ <;> norm_num [hp, hq]

theorem separation (p q : Idx n) (h : p ≠ q) : ratio p q ≠ 1 := by
  unfold ratio
  exact fun he => h (ti_momentum_roots_injective n ((div_eq_one_iff_eq (root_ne q)).mp he))

theorem geometric (p q : Idx n) (h : p ≠ q) :
    overlap p q = (ratio p q ^ n - 1) / (ratio p q - 1) / (n:ℂ) := by
  unfold overlap
  rw [Fin.sum_univ_eq_sum_range (fun i => ratio p q ^ i), geom_sum_eq (separation p q h)]

theorem orthogonal (p q : Idx n) (h : p.val%2 = q.val%2) :
    overlap p q = if q = p then 1 else 0 := by
  by_cases he : q = p
  · subst q
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp [overlap, ratio, div_self (root_ne p), hn]
  · rw [ite_eq_right he, geometric p q (Ne.symm he), same_root p q h]
    simp

theorem cross (p q : Idx n) (h : p.val%2 ≠ q.val%2) :
    overlap p q = 2 / (1 - ratio p q) / n := by
  have hpq : p ≠ q := by rintro rfl; exact h rfl
  rw [geometric p q hpq, opposite_root p q h, show (-1:ℂ)-1 = -2 by norm_num,
    show ratio p q - 1 = -(1 - ratio p q) by ring, neg_div_neg_eq]

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
