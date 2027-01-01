/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.LiteralLaw
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Scale

@[expose] public section

/-!
# Sparse classical inputs separated by source

The first premise is a restriction of the coupled overlap gap to the
needed grid. The second concerns a high-overlap energy sum on independent
samples. These are distinct inputs and no implication between them is
used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Regular Real
open scoped ENNReal

/-- Failure of the energy-sum exclusion used at the independent
endpoint. It ranges over all classical assignment pairs. -/
def pairFailure {V : Type} [Fintype V] (a θ : ℝ) : Test V := fun f g =>
  ∃ x y, a ≤ overlap x y ∧ 2 * θ * Fintype.card V ≤ f x + g y

/-- Sparse coupled gap from reference 31, Theorem 8.12, at the
fractions and integer mean counts used here. -/
def gapInput (k t : ℕ) (a b θ : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ i ≤ L,
    literalLaw k (V := Fin (size k L j)) (fun f g => ¬avoids a b θ f g)
      ((L-i)*blockSize t j) (i*blockSize t j) ≤ ENNReal.ofReal (rare C (size k L j))

/-- Independent sparse endpoint estimate. The exceptional probability
is explicitly required to decay exponentially. A bound with a positive
exponent on the exceptional term does not give this input. -/
def endpointInput (k t : ℕ) (a θ : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    literalLaw k (V := Fin (size k L j)) (pairFailure a θ)
      0 (L*blockSize t j) ≤ ENNReal.ofReal (rare C (size k L j))

/-- Increasing the positive error constant weakens either premise. -/
theorem rare_mono {A B : ℝ} (ha : 0 < A) (h : A ≤ B) (n : ℕ) :
    rare A n ≤ rare B n :=
  mul_le_mul h (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha h))) (exp_pos _).le (ha.le.trans h)

/-- An endpoint failure is included in the two-replica energy event. -/
theorem pair_witness {V : Type} [Fintype V] [DecidableEq V]
    {f g : (V → Bool) → ℝ} {a θ : ℝ}
    (h : ¬separated a θ f g) : pairFailure a θ f g := by
  by_contra hn
  exact h (separated_of_energy fun x y hx =>
    lt_of_not_ge fun he => hn ⟨x,y,hx,he⟩)

/-- Combine the two sparse classical premises after converting the
literal signs exactly. No properties of regular random graphs enter. -/
theorem geometry_of_inputs {k t : ℕ} {a b θ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hg : gapInput k t a b θ) (he : endpointInput k t a θ) :
    Geometry k t θ := by
  refine ⟨a,b,ha,hab,hb,fun L hL => ?_⟩
  obtain ⟨A,hA,hg⟩ := hg L hL
  obtain ⟨B,hB,he⟩ := he L hL
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hg,he] with j hg he
  constructor
  · intro i hi
    rw [← literal_law]
    exact (hg i hi).trans (ENNReal.ofReal_le_ofReal (rare_mono hA (le_max_left _ _) _))
  · unfold sparseEnd
    refine (mixture_mono k (C := pairFailure a θ) (fun _ _ h => pair_witness h) _ _).trans ?_
    rw [← literal_law]
    exact he.trans (ENNReal.ofReal_le_ofReal (rare_mono hB (le_max_right _ _) _))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
