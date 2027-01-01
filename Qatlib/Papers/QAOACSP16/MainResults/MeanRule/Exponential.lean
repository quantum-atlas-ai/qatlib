/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Original
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exponential coefficient in the final m/√D bound

For each arity bound, the threshold on D is uniform over the number
of clauses, all individual scope geometries, and the predicate laws.
At sufficiently large D, the small positive site gains already cover
the share of m/√D allotted to all low-degree sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPFamily Greedy Dependence Filter

/-- The explicit threshold for the final, stronger coefficient depends
only on k. This proof imposes no relation between D and m. -/
theorem eventually_ready (k : ℕ) :
    ∀ᶠ D : ℕ in atTop, 0 < D ∧ rate k * threshold k ^ 2 ≤ low k * Real.sqrt D := by
  have ht : Tendsto (fun D : ℕ => Real.sqrt D) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually
    (eventually_ge_atTop (rate k*threshold k^2/low k))] with D hd hs
  exact ⟨hd,(div_le_iff₀' (low_pos k)).mp hs⟩

section Family

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (b : V → Bool) {k D : ℕ}
variable (ht : F.Typical)
variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (hw : F.BoundedArity k) (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
include ht hb hw h₂ htop

/-- If every nonisolated site has high degree, even the stronger
root-degree statement has the single-exponential coefficient. -/
theorem high_sum (hh : ∀ j, (atVertex F.scope j).Nonempty →
    threshold k ≤ Real.sqrt (atVertex F.scope j).card) :
    1/(2:ℝ)^(21*k+13) * (∑ j, Real.sqrt (atVertex F.scope j).card) ≤
      Centered.average F b := by
  rw [← rate_eq,total F b ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (atVertex F.scope j).eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact nonnegative F j b ht hb
  exact large F j b ht hb hw h₂ htop (hh j h)

/-- The final inequality in (6.19) with its single-exponential rate,
under the explicit large-D condition, allowing mixed local degrees. -/
theorem final_count (hi : Function.Injective F.scope) (hd : F.BoundedDegree D)
    (hD : 0 < D) (hs : rate k * threshold k ^ 2 ≤ low k * Real.sqrt D) :
    rate k * F.m / Real.sqrt D ≤ Centered.average F b := by
  have h := incidence F.scope (fun i => Finset.card_pos.mp (by have := h₂ i;omega))
  have hc : (F.m:ℝ) ≤ ∑ j, ((atVertex F.scope j).card:ℝ) := by exact_mod_cast h
  rw [total F b ht]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (rate_pos k).le) (Real.sqrt_nonneg _)) ?_
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => incidence_rate F j b ht hb hw h₂ htop hi hd hD hs

end Family

/-- For every k, all sufficiently large D simultaneously admit the
coefficient 2⁻⁽²¹ᵏ⁺¹³⁾ on the mean satisfied fraction, uniformly over
all problem sizes and over either fixed fallback on each bit. -/
theorem exponential (k : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
      (F : CSPFamily V P) (b : V → Bool),
      F.Typical → (∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1) →
      F.BoundedArity k → (∀ i, 2 ≤ (F.scope i).card) →
      (∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0) →
      Function.Injective F.scope → F.BoundedDegree D →
      F.muFamily + 1/(2:ℝ)^(21*k+13) / Real.sqrt D ≤ observed F b := by
  filter_upwards [eventually_ready k] with D h
  intro V P _ _ _ _ F b ht hb hw h₂ htop hi hd
  rw [← rate_eq]
  exact transfer F b (final_count F b ht hb hw h₂ htop hi hd h.1 h.2)

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
