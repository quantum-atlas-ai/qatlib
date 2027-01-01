/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hyperedge moments for the large-degree formula

The entrywise powers in Eqs. (8.19) and (8.23) come from independent
path indices. These algebraic identities apply to arbitrary complex
weights, including the incoming messages in arXiv:2110.14206v3.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p : ℕ} (k : ℕ) (β γ : Fin p → ℝ) (h : Bits p → ℂ)

/-- Independent paths with a pair of spin insertions yield the
entrywise power of the one-path moment. -/
theorem paired_moment (j l : Pos p) :
    ∑ b : Paths p k, weight β h b * (product b j : ℂ) * (product b l : ℂ) =
    moment β h j l ^ k := by
  rw [moment,← factor_sum k (fun a => f β a * h a * (sgn (a j) (a l) : ℂ))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [weight,product,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc (_ * _),← Complex.ofReal_mul,pair_spin]

/-- The quadratic term of the cosine expansion has exactly the exponent
in Eqs. (8.19) and (8.21). In particular, the power is q−1. -/
theorem quadratic (a : Bits p) :
    -(1/2:ℂ) * ∑ b : Paths p k, weight β h b * (attached γ a b : ℂ)^2 =
    exponent k γ (moment β h) a := by
  unfold exponent
  congr 1
  simp only [attached,Complex.ofReal_sum,Complex.ofReal_mul,pow_two,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← paired_moment k β h j l,← pair_spin,Complex.ofReal_mul]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The readout instead uses all paths in the central hyperedge,
so the resulting power is q. -/
theorem readout (j : Pos p) :
    ∑ b : Paths p k, (phase γ b : ℂ) * ((product b j : ℂ) * weight β h b) =
    ∑ l, (Gamma γ l : ℂ) * moment β h j l ^ k := by
  simp only [phase,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← paired_moment k β h j l,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
