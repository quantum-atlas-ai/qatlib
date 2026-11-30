/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Unit output for an order

[SchmidtVollmer2005] uses a period lattice scaled by a positive integer.
Dividing its approximants by the same scale transports the coordinate
error. For an order in the ring of integers, restrict the weighted
logarithmic embedding along the inclusion of units. The kernel is the
order's finite root-of-unity subgroup. An exact recovered lattice basis
then gives coordinates on the quotient by this subgroup. A candidate
sublattice has the same index as its preimage in the units.
-/

@[expose] public section

namespace Qatlib.Papers.SchmidtV05.OrderUnits

open Module NumberField
open NumberField.Units.dirichletUnitTheorem
open scoped BigOperators NumberField

variable (K : Type*) [Field K]

/-- Send a unit of an order into the units of the ring of integers. -/
def includedUnits (O : Subring (𝓞 K)) : Oˣ →* (𝓞 K)ˣ :=
  Units.map O.subtype.toMonoidHom

/-- Restricting to the order preserves the distinction between units. -/
theorem includedUnits_injective (O : Subring (𝓞 K)) :
    Function.Injective (includedUnits K O) := by
  intro u v h
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun a : (𝓞 K)ˣ => a.val) h

variable [NumberField K]

/-- The weighted logarithmic embedding restricted to the order. -/
noncomputable def orderLog (O : Subring (𝓞 K)) : Additive Oˣ →+ logSpace K :=
  (NumberField.Units.logEmbedding K).comp (includedUnits K O).toAdditive

/-- The roots of unity of the ambient field that occur as units of the order. -/
def orderTorsion (O : Subring (𝓞 K)) : Subgroup Oˣ :=
  (NumberField.Units.torsion K).comap (includedUnits K O)

/-- The order has a finite torsion subgroup. -/
theorem orderTorsion_finite (O : Subring (𝓞 K)) : Finite (orderTorsion K O) := by
  refine Finite.of_injective
    (fun a : orderTorsion K O => (⟨includedUnits K O a.val, a.property⟩ :
      NumberField.Units.torsion K)) ?_
  intro u v h
  apply Subtype.ext
  exact includedUnits_injective K O (congrArg Subtype.val h)

/-- The kernel is exactly the order's torsion, so the free coordinates
live on the quotient by roots of unity. -/
theorem orderLog_ker (O : Subring (𝓞 K)) :
    (orderLog K O).ker = (orderTorsion K O).toAddSubgroup := by
  ext u
  rw [AddMonoidHom.mem_ker]
  exact logEmbedding_eq_zero_iff

/-- Each recovered exact logarithmic basis vector lifts to a unit of the
order. The theorem represents the algebraic output from a recovered basis. -/
theorem basis_lifts (O : Subring (𝓞 K)) {r : ℕ} (b : Basis (Fin r) ℤ (orderLog K O).range) :
    ∃ u : Fin r → Oˣ, ∀ i, orderLog K O (Additive.ofMul (u i)) = (b i).val := by
  classical
  have h (i : Fin r) : ∃ u : Oˣ, orderLog K O (Additive.ofMul u) = (b i).val := by
    obtain ⟨a, ha⟩ := (b i).property
    exact ⟨a.toMul, ha⟩
  choose u hu using h
  exact ⟨u, hu⟩

/-- Units lifting a recovered basis generate every order unit together
with its torsion. -/
theorem factorization_from_basis (O : Subring (𝓞 K)) {r : ℕ}
    (b : Basis (Fin r) ℤ (orderLog K O).range) (u : Fin r → Oˣ)
    (hu : ∀ i, orderLog K O (Additive.ofMul (u i)) = (b i).val)
    (x : Oˣ) :
    ∃ (z : Fin r → ℤ) (ζ : orderTorsion K O), x = ζ.val * ∏ i, u i ^ (z i) := by
  classical
  let target := (orderLog K O).rangeRestrict (Additive.ofMul x)
  let z (i : Fin r) := b.repr target i
  let word : Oˣ := ∏ i, u i ^ (z i)
  have hlog (i : Fin r) :
      (orderLog K O).rangeRestrict (Additive.ofMul (u i)) = b i := Subtype.ext (hu i)
  have hp : (orderLog K O).rangeRestrict (Additive.ofMul word) = target := by
    simp only [word, ofMul_prod, ofMul_zpow, map_sum, map_zsmul, hlog]
    exact b.sum_repr target
  have hx := congrArg Subtype.val hp
  change orderLog K O (Additive.ofMul word) = orderLog K O (Additive.ofMul x) at hx
  let ζ := x * word⁻¹
  have hz : Additive.ofMul ζ ∈ (orderLog K O).ker := by
    rw [AddMonoidHom.mem_ker]
    simp only [ζ, ofMul_mul, ofMul_inv, map_add, map_neg, hx, add_neg_cancel]
  rw [orderLog_ker] at hz
  refine ⟨z, ⟨ζ, hz⟩, ?_⟩
  change x = (x * word⁻¹) * word
  simp

/-- A lattice basis exposes the free integer coordinates of the units
modulo the finite torsion subgroup. -/
noncomputable def freeCoordinates (O : Subring (𝓞 K)) {r : ℕ}
    (b : Basis (Fin r) ℤ (orderLog K O).range) :
    (Additive Oˣ ⧸ (orderTorsion K O).toAddSubgroup) ≃+ (Fin r → ℤ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (orderLog_ker K O).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (orderLog K O)).trans
      (b.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r))).toAddEquiv)

/-- The group generated up to torsion by a recovered sublattice has its index.
In particular, a finite-index logarithmic candidate gives a finite-index
candidate among the units. -/
theorem candidate_index (O : Subring (𝓞 K)) (L : AddSubgroup (orderLog K O).range) :
    (L.comap (orderLog K O).rangeRestrict).index = L.index :=
  L.index_comap_of_surjective (orderLog K O).rangeRestrict_surjective

/-- The unit candidate is full exactly when the logarithmic candidate is full. -/
theorem candidate_full_iff (O : Subring (𝓞 K)) (L : AddSubgroup (orderLog K O).range) :
    L.comap (orderLog K O).rangeRestrict = ⊤ ↔ L = ⊤ := by
  constructor
  · intro h
    apply le_antisymm le_top
    intro y _
    obtain ⟨a, rfl⟩ := (orderLog K O).rangeRestrict_surjective y
    have ha : a ∈ L.comap (orderLog K O).rangeRestrict := by rw [h]; exact AddSubgroup.mem_top a
    exact ha
  · rintro rfl
    exact AddSubgroup.comap_top _

/-- Returning from the `N`-scaled period basis divides its absolute
coordinate error by `N`. -/
theorem unscale_error (N x approx : ℝ) (hN : 0 < N) (h : |approx - N * x| < 1) :
    |approx / N - x| < 1 / N := by
  have he : approx / N - x = (approx - N * x) / N := by field_simp
  rw [he, abs_div, abs_of_pos hN]
  exact div_lt_div_of_pos_right h hN

end Qatlib.Papers.SchmidtV05.OrderUnits
