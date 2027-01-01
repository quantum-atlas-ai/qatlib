/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Decompose
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite hypercontractive estimate allowing repeated supports

Induct on the available coordinates and remove one site at a time.
When all remaining supports are empty the multiplicity bound gives
the required Cauchy inequality, including the zero polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

variable {n l : ℕ} {ι : Type}

variable (S : Finset ι) (u : ι → Finset (Fin n)) (a : ι → ℝ) (w : ι → ℕ)

private theorem constant_bound (hw : capped S u w) (hu : ∀ j ∈ S, u j = ∅)
    (l : ℕ) (x : Basis n) : form S u a x ^ 2 ≤ energy l S u a w := by
  have h₁ (j : ι) (hj : j ∈ S) : S.card ≤ w j := by
    refine (Finset.card_le_card ?_).trans (hw j hj)
    exact fun k hk => Finset.mem_filter.mpr ⟨hk,(hu k hk).trans (hu j hj).symm⟩
  have h₂ : form S u a x = ∑ j ∈ S, a j :=
    Finset.sum_congr rfl fun j hj => by simp [hu j hj,chi]
  rw [h₂]
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := a)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [hu j hj,Finset.card_empty,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁ j hj) (sq_nonneg _)

private theorem inactive (i : Fin n) (hu : ∀ j ∈ S, i ∉ u j) (x : Basis n) :
    form S u a (toggle i x) = form S u a x :=
  Finset.sum_congr rfl fun j hj => by rw [chi_toggle (hu j hj)]

/-- Hypercontractivity on a finite cube with multiplicity weights.
A unique support may use weight one, while up to h coincident terms
may use weight h without first adding their signed coefficients. -/
theorem even_moment (hl : 0 < l) (hw : capped S u w) :
    (𝔼 x, (form S u a x)^(2*l)) ≤ (energy l S u a w)^l := by
  suffices aux : ∀ B : Finset (Fin n), ∀ (E : Finset ι) (v : ι → Finset (Fin n)),
      (∀ j ∈ E, v j ⊆ B) → capped E v w →
        (𝔼 x, (form E v a x)^(2*l)) ≤ (energy l E v a w)^l from
    aux Finset.univ S u (fun _ _ => Finset.subset_univ _) hw
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro E v h cap
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (constant_bound E v a w cap
      (fun j hj => Finset.Subset.antisymm (h j hj) (Finset.empty_subset _)) l x) _
  | @insert i B hi ih =>
    intro E v h cap
    have h₀ : ∀ j ∈ omitBit i E v, v j ⊆ B := by
      intro j hj z hz
      obtain ⟨hE,hj⟩ := Finset.mem_filter.mp hj
      exact (Finset.mem_insert.mp (h j hE hz)).resolve_left (fun e => hj (e ▸ hz))
    have h₁ : ∀ j ∈ withBit i E v, rest i v j ⊆ B := by
      intro j hj z hz
      obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
      exact (Finset.mem_insert.mp (h j (Finset.mem_filter.mp hj).1 hz)).resolve_left hne
    simp_rw [form_split i E v,energy_split i E v]
    exact branch hl (toggle i) (fun x => (bitSign x i : ℝ)) (sign_sq i) (toggle_sign i)
      (inactive _ _ _ _ fun j hj => fun hv => hi (h₀ j hj hv))
      (inactive _ _ _ _ fun j hj => fun hv => hi (h₁ j hj hv))
      (energy_nonneg _ _ _ _) (energy_nonneg _ _ _ _)
      (ih _ _ h₀ (cap_omit _ _ _ _ cap)) (ih _ _ h₁ (cap_with _ _ _ _ cap))

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
