/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

/-!
# Nonzero frequency enumeration by coset and power

The two classical indices in [MooreEtAl2002], §3, select a quotient
representative and a cyclic-power index. Multiplying the resulting unit
by the nonzero phase shift permutes the frequencies.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators

namespace Qatlib.Papers.AffineHSP02.MainResults

variable {G : Type} [Group G]

/-- The quotient representative and the subgroup element reconstruct the group element. -/
noncomputable def cosetProduct (H : Subgroup G) : (G ⧸ H) × H ≃ G where
  toFun x := Quotient.out x.1 * (x.2 : G)
  invFun g := ((g : G ⧸ H), ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g,
    QuotientGroup.eq.mp (Quotient.out_eq _)⟩)
  left_inv := by
    rintro ⟨k, h⟩
    have hk : ((Quotient.out k * (h : G) : G) : G ⧸ H) = k := by
      rw [← Quotient.out_eq k]
      exact QuotientGroup.eq.mpr (by simp [h.property])
    apply Prod.ext
    · exact hk
    · apply Subtype.ext
      change (Quotient.out ((Quotient.out k * (h : G) : G) : G ⧸ H))⁻¹ *
        (Quotient.out k * (h : G)) = h
      rw [hk]
      simp
  right_inv := by
    intro g
    simp

/-- The quotient label and exponent enumerate the full group, then a fixed
shift multiplies every frequency on the right. -/
noncomputable def affineFrequencyEquiv (a shift : G) (ha : IsOfFinOrder a) :
    (G ⧸ Subgroup.zpowers a) × Fin (orderOf a) ≃ G :=
  ((Equiv.prodCongr (Equiv.refl _) (finEquivZPowers ha)).trans
    (cosetProduct (Subgroup.zpowers a))).trans
    (Equiv.mulRight shift)

/-- The selected frequency is the quotient representative times the
cyclic multiplier followed by the fixed phase shift. -/
theorem affine_frequency_equiv_apply (a shift : G) (ha : IsOfFinOrder a)
    (k : G ⧸ Subgroup.zpowers a) (u : Fin (orderOf a)) :
    affineFrequencyEquiv a shift ha (k,u) = Quotient.out k * a ^ u.val * shift := by
  rfl

/-- Summing a function of the shifted frequency over all recorded label pairs
is exactly the sum over the whole nonzero frequency group. -/
theorem sum_affine_frequencies [Fintype G] (a shift : G) (ha : IsOfFinOrder a)
    [Fintype (G ⧸ Subgroup.zpowers a)] {R : Type} [AddCommMonoid R] (f : G → R) :
    (∑ x : (G ⧸ Subgroup.zpowers a) × Fin (orderOf a),
      f (Quotient.out x.1 * a ^ x.2.val * shift)) = ∑ g : G, f g := by
  apply Fintype.sum_equiv (affineFrequencyEquiv a shift ha)
  intro x
  rw [affine_frequency_equiv_apply]

end Qatlib.Papers.AffineHSP02.MainResults
