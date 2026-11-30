/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A support lower bound from face-walk mixing

The support recursion and indicator mixing estimates of [GayJeronimo2026QLTC],
Proposition 6.2.2 and Lemma 5.3.1, give the pointwise support bound in Theorem 6.3.1.
The input matrices are the face walks of a fixed degree, and the hypotheses supply their
mixing bounds on the given nonempty support. Establishing those hypotheses from the cubical
complex and its cosheaf requires the preceding results in the source.

[Versioned source](https://arxiv.org/html/2609.20780v1#S6.SS3)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QLTCCodes26.SyndromeRepair

open scoped BigOperators

variable {I L : Type*} [Fintype I] [Fintype L]

/-- The unnormalized pairing of a support indicator with its image under a face walk. -/
def indicatorPairing (S : Finset I) (W : I → I → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, W x y

/-- For a nonempty support, summing the walk mixing bounds and using the support
recursion gives the lower bound `(1 - λ L) Z / Q` of [GayJeronimo2026QLTC],
Theorem 6.3.1. Here `Z` counts all faces, `L` sums the recursion coefficients, and
`Q` sums their products with the respective mixing coefficients. -/
theorem support_card_lower_bound (S : Finset I) (hS : S.Nonempty) (W : L → I → I → ℝ)
    (b β : L → ℝ) (spectralRate : ℝ) (hb : ∀ i, 0 ≤ b i) (hQ : 0 < ∑ i, b i * β i)
    (hrecursion : (S.card : ℝ) ≤ ∑ i, b i * indicatorPairing S (W i))
    (hmix : ∀ i, indicatorPairing S (W i) ≤
      spectralRate * S.card + β i * (S.card : ℝ) ^ 2 / Fintype.card I) :
    (1 - spectralRate * ∑ i, b i) * Fintype.card I / (∑ i, b i * β i) ≤ (S.card : ℝ) := by
  have hSpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hIpos : 0 < (Fintype.card I : ℝ) :=
    hSpos.trans_le (Nat.cast_le.mpr (Finset.card_le_univ S))
  have hsum : (S.card : ℝ) ≤
      (∑ i, b i) * (spectralRate * S.card) +
        (∑ i, b i * β i) * ((S.card : ℝ) ^ 2 / Fintype.card I) := by
    calc
      _ ≤ ∑ i, b i * indicatorPairing S (W i) := hrecursion
      _ ≤ ∑ i, b i * (spectralRate * S.card + β i * (S.card : ℝ) ^ 2 / Fintype.card I) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmix i) (hb i)
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hscaled : 1 ≤ spectralRate * (∑ i, b i) + (∑ i, b i * β i) * S.card / Fintype.card I := by
    apply (mul_le_mul_iff_right₀ hSpos).mp
    calc
      (S.card : ℝ) * 1 = S.card := mul_one _
      _ ≤ _ := hsum
      _ = _ := by ring
  apply (div_le_iff₀ hQ).mpr
  have hcancel := (le_div_iff₀ hIpos).mp (show
    1 - spectralRate * (∑ i, b i) ≤ (∑ i, b i * β i) * S.card / Fintype.card I by linarith)
  simpa only [mul_comm (∑ i, b i * β i)] using hcancel

end Qatlib.Papers.QLTCCodes26.SyndromeRepair
