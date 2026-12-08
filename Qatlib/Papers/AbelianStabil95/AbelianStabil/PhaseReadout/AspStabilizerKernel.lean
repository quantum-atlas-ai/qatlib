/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCoordinateLabels
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.RationalRecovery

@[expose] public section

/-!
# Recovering the source stabilizer as rational congruences

[Kitaev1995], Sections 1 and 4. Upon generation of the orbit
character group, the measured rational coordinate labels determine
the original stabilizer by integral dot-products. This identifies
the system of congruences passed to the classical lattice recovery.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Lattice coordinates represent the negative of its quotient
value as the corresponding sum of negative generator classes. -/
private theorem asp_negative_lattice_coords {k : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (a : I) (g : AspLattice k) :
    -(QuotientAddGroup.mk g : AspSourceQuotient k a) =
      ∑ j : Fin k, g j • (-aspSourceCoordinate k a j) := by
  let π : AspLattice k →+ AspSourceQuotient k a :=
    QuotientAddGroup.mk' (AddAction.stabilizer (AspLattice k) a)
  have hsum : (∑ j : Fin k, g j • Pi.single j (1 : ℤ)) = g := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  change -π g = _
  conv_lhs => rw [← hsum, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, zsmul_neg]
  rfl

/-- Finite lattice addition is sent to multiplication of character values. -/
private theorem asp_char_map_sum {E T : Type} [AddCommGroup E] (χ : AddChar E ℂ)
    (s : Finset T) (g : T → E) :
    χ (∑ j ∈ s, g j) = ∏ j ∈ s, χ (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- Evaluation on a lattice element is the complex phase of the
dot product with its measured rational coordinate labels. -/
theorem asp_source_label_dot_phase {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (g : AspLattice k) :
    χ (-(QuotientAddGroup.mk g : AspSourceQuotient k a)) =
      eigenPhase (∑ j : Fin k, (g j : ℝ)*(aspSourceCharacterLabel a χ j : ℝ)) := by
  rw [asp_negative_lattice_coords a g, asp_char_map_sum]
  simp_rw [AddChar.map_zsmul_eq_zpow, asp_source_label_eigenphase]
  unfold eigenPhase
  simp_rw [← Complex.exp_int_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- If the decoded characters generate the whole source character
group, the original black-box action fixes a lattice vector exactly
when every measured rational dot product is integral. -/
theorem asp_source_stabilizer_congruences {k m : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) (g : AspLattice k) :
    g +ᵥ a = a ↔ ∀ i, ∃ z : ℤ,
      (∑ j : Fin k, (g j : ℚ)*aspSourceCharacterLabel a (χ i) j) = (z : ℚ) := by
  let E := AspSourceQuotient k a
  let S := AddAction.stabilizer (AspLattice k) a
  let q : E := QuotientAddGroup.mk g
  have hact : g +ᵥ a = a ↔ q = 0 := by
    change g ∈ S ↔ g ∈ AddMonoidHom.ker (QuotientAddGroup.mk' S)
    rw [QuotientAddGroup.ker_mk']
  have hint (i : Fin m) :
      χ i (-q) = 1 ↔ ∃ z : ℤ,
        (∑ j : Fin k, (g j : ℚ)*aspSourceCharacterLabel a (χ i) j) = (z : ℚ) := by
    rw [asp_source_label_dot_phase a (χ i) g, eigenPhase_eq_one_iff]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, by exact_mod_cast hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z, by exact_mod_cast hz⟩
  rw [hact]
  constructor
  · intro h i
    apply (hint i).1
    rw [h, neg_zero, AddChar.map_zero_eq_one]
  · intro hh
    let T : AddSubgroup (AddChar E ℂ) :=
      { carrier := {η | η (-q) = 1}
        zero_mem' := rfl
        add_mem' := by
          intro η ψ hη hψ
          change η (-q) = 1 at hη
          change ψ (-q) = 1 at hψ
          change (η+ψ) (-q) = 1
          rw [AddChar.add_apply, hη, hψ, one_mul]
        neg_mem' := by
          intro η hη
          change η (-q) = 1 at hη
          change (-η) (-q) = 1
          rw [AddChar.neg_apply', hη, inv_one] }
    have hsub : AddSubgroup.closure (Set.range χ) ≤ T := by
      apply (AddSubgroup.closure_le T).2
      rintro _ ⟨i,rfl⟩
      exact (hint i).2 (hh i)
    rw [hgen] at hsub
    have hdual : AddChar.doubleDualEmb (-q) =
        (AddChar.doubleDualEmb (0 : E) : AddChar (AddChar E ℂ) ℂ) := by
      apply AddChar.ext
      intro η
      have he : η ∈ T := hsub (by simp)
      change η (-q) = 1 at he
      rw [AddChar.doubleDualEmb_apply, AddChar.doubleDualEmb_apply, he, AddChar.map_zero_eq_one]
    exact neg_eq_zero.mp (AddChar.doubleDualEmb_injective hdual)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
