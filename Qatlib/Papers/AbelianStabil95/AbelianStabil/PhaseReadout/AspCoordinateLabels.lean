/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSourceOrbit
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.AbelianSampling.OrbitCharacterCoordsSubgoalQuan
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscaleBisection

@[expose] public section

/-!
# Rational labels of source orbit characters

[Kitaev1995], Section 4 and (21). The coordinate shifts have the same
normalized character vector. Their negative-character eigenphases
determine the character and have rational representatives in the
unit interval.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The coordinate vectors with integer coefficients sum to the
original lattice element. -/
private theorem asp_lattice_coordinate_sum (k : ℕ) (g : AspLattice k) :
    (∑ j : Fin k, (g j) • Pi.single j (1 : ℤ)) = g := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The actual coordinate shifts generate the stabilizer quotient. -/
theorem asp_source_coordinates_generate {k : ℕ} {I : Type} [AddAction (AspLattice k) I] (a : I) :
    AddSubgroup.closure (Set.range (aspSourceCoordinate k a)) = ⊤ := by
  let S := AddAction.stabilizer (AspLattice k) a
  let π : AspLattice k →+ AspSourceQuotient k a := QuotientAddGroup.mk' S
  let H := AddSubgroup.closure (Set.range (aspSourceCoordinate k a))
  apply top_unique
  intro q _
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective S q
  change π g ∈ H
  rw [← asp_lattice_coordinate_sum k g, map_sum]
  apply H.sum_mem
  intro j _
  rw [map_zsmul]
  exact H.zsmul_mem (AddSubgroup.subset_closure ⟨j, rfl⟩) (g j)

/-- Each negative-character coordinate is a power of the root whose
order is the original orbit size. -/
theorem asp_source_coordinate_root {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) :
    ∃ p : Fin (Fintype.card (AspSourceQuotient k a)),
      χ (-aspSourceCoordinate k a j) = primRoot (Fintype.card (AspSourceQuotient k a)) ^ p.val := by
  let E := AspSourceQuotient k a
  let q := Fintype.card E
  have hq : q ≠ 0 := Fintype.card_ne_zero
  have h : χ (-aspSourceCoordinate k a j)^q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  obtain ⟨p, hp, hval⟩ := (isPrimitiveRoot_primRoot hq).eq_pow_of_pow_eq_one h
  exact ⟨⟨p, hp⟩, hval.symm⟩

/-- A rational eigenphase coordinate with the sign convention of the
actual permutation phase readout. -/
def aspSourceCharacterLabel {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) : ℚ :=
  ((Classical.choose (asp_source_coordinate_root a χ j)).val : ℚ) /
    Fintype.card (AspSourceQuotient k a)

/-- Every label is the canonical nonnegative representative below one. -/
theorem asp_source_label_range {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) :
    0 ≤ aspSourceCharacterLabel a χ j ∧ aspSourceCharacterLabel a χ j < 1 := by
  let p := Classical.choose (asp_source_coordinate_root a χ j)
  let q := Fintype.card (AspSourceQuotient k a)
  have hq : (0 : ℚ) < q := by exact_mod_cast (show 0 < q from Fintype.card_pos)
  constructor
  · change (0 : ℚ) ≤ (p.val : ℚ)/q
    exact div_nonneg (Nat.cast_nonneg _) hq.le
  · change (p.val : ℚ)/q < 1
    rw [div_lt_iff₀ hq, one_mul]
    exact_mod_cast p.isLt

/-- The source character eigenvalue is the complex phase of its rational label. -/
theorem asp_source_label_eigenphase {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) :
    χ (-aspSourceCoordinate k a j) = eigenPhase (aspSourceCharacterLabel a χ j : ℝ) := by
  let p := Classical.choose (asp_source_coordinate_root a χ j)
  let q := Fintype.card (AspSourceQuotient k a)
  have hroot : primRoot q = eigenPhase (1/(q : ℝ)) := by
    unfold primRoot eigenPhase
    push_cast
    congr 1
    ring
  have hp : χ (-aspSourceCoordinate k a j) = primRoot q ^ p.val :=
    Classical.choose_spec (asp_source_coordinate_root a χ j)
  rw [hp, hroot, eigenPhase_pow]
  unfold aspSourceCharacterLabel
  push_cast
  congr 1
  change (p.val : ℝ)*(1/(q : ℝ)) = (p.val : ℝ)/(q : ℝ)
  ring

/-- The actual orbit character state is normalized. -/
theorem asp_source_character_normalized {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    Normalized (orbitFourierVec (AspSourceQuotient k a) χ) := by
  apply (normalized_iff_inner_self _).2
  have h := (orbitFourierBasisSubgoal (AspSourceQuotient k a)).1 χ χ
  simpa only [ite_true] using h

/-- The vector of rational readouts distinguishes all source characters. -/
theorem asp_source_label_injective {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I] (a : I) :
    Function.Injective (aspSourceCharacterLabel (k := k) a) := by
  intro χ η h
  apply inv_injective
  refine (orbitCharacterCoordsSubgoal (AspSourceQuotient k a) k
    (aspSourceCoordinate k a) (asp_source_coordinates_generate (k := k) a)).1 _ _ ?_
  intro j
  change χ (-aspSourceCoordinate k a j) = η (-aspSourceCoordinate k a j)
  rw [asp_source_label_eigenphase a χ j, asp_source_label_eigenphase a η j, congrFun h j]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
