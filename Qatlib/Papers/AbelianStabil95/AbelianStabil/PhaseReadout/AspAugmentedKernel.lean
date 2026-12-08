/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspModularRows

@[expose] public section

/-!
# Augmented integer presentation of the modular stabilizer

[Kitaev1995], Sections 1 and 4. The decoded modular rows can be
presented as homogeneous integer equations by adjoining one
quotient variable per row. The augmented kernel projects
bijectively to the stabilizer, with entry magnitudes bounded
by the common modulus.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Classical BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The matrix with the cleared rows in the first block and the
negative modulus times the identity in the witness block. -/
def aspAugmentedMatrix {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    Matrix (Fin m) (Fin k ⊕ Fin m) ℤ :=
  Matrix.of fun i v => match v with
  | .inl j => aspModularRow b i j
  | .inr j => if i = j then -(aspRowModulus b : ℤ) else 0

/-- Applying the augmented matrix subtracts the scaled quotient
witness from the dot product of each cleared row. -/
theorem asp_augmented_matrix_row {k m : ℕ} (b : Fin m → Fin k → ℚ)
    (g : AspLattice k) (w : Fin m → ℤ) (i : Fin m) :
    (aspAugmentedMatrix b *ᵥ Sum.elim g w) i =
      (∑ j : Fin k, g j * aspModularRow b i j) - (aspRowModulus b : ℤ)*w i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, aspAugmentedMatrix,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (i : Fin m)]
  · rw [ite_eq_left rfl, neg_mul, sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  · intro j _ h
    simp [Ne.symm h]
  · simp

/-- Solutions to the modular rows correspond to a unique integer
witness in the augmented kernel. -/
theorem asp_modular_rows_unique_lift {k m : ℕ} (b : Fin m → Fin k → ℚ) (g : AspLattice k) :
    (∀ i, (aspRowModulus b : ℤ) ∣ ∑ j : Fin k, g j * aspModularRow b i j) ↔
      ∃! w : Fin m → ℤ, aspAugmentedMatrix b *ᵥ Sum.elim g w = 0 := by
  have hd : (aspRowModulus b : ℤ) ≠ 0 := by exact_mod_cast (asp_row_modulus_pos b).ne'
  constructor
  · intro h
    choose w hw using h
    refine ⟨w, ?_, ?_⟩
    · funext i
      rw [asp_augmented_matrix_row, hw, sub_self]
      rfl
    · intro z hz
      funext i
      have he := congrFun hz i
      rw [asp_augmented_matrix_row, hw] at he
      exact (mul_left_cancel₀ hd (sub_eq_zero.mp he)).symm
  · rintro ⟨w,hw,_⟩ i
    refine ⟨w i, ?_⟩
    have h := congrFun hw i
    rw [asp_augmented_matrix_row] at h
    exact sub_eq_zero.mp h

/-- After successful character generation, the augmented integer
kernel has the same stabilizer coordinates as the actual source
action. The bound applies to all matrix entries. -/
theorem asp_source_augmented_stabilizer {k m n : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (e : I ↪ Reg n)
    (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) :
    let b := fun i j => aspSourceCharacterLabel a (χ i) j
    (∀ i v, (aspAugmentedMatrix b i v).natAbs ≤ 2^n) ∧
    (∀ g : AspLattice k, g +ᵥ a = a ↔
      ∃! w : Fin m → ℤ, aspAugmentedMatrix b *ᵥ Sum.elim g w = 0) := by
  let b := fun i j => aspSourceCharacterLabel a (χ i) j
  obtain ⟨_,hd,hrows,hstab,_⟩ := asp_source_modular_stabilizer a e χ hgen
  constructor
  · intro i v
    cases v with
    | inl j =>
      obtain ⟨h₀,h₁⟩ := hrows i j
      have hc := Int.natAbs_of_nonneg h₀
      change (aspModularRow b i j).natAbs ≤ 2^n
      have h : (aspModularRow b i j).natAbs ≤ aspRowModulus b := by
        exact_mod_cast (show ((aspModularRow b i j).natAbs : ℤ) ≤ (aspRowModulus b : ℤ) by
          rw [hc]
          exact h₁.le)
      exact h.trans hd
    | inr j =>
      by_cases h : i = j
      · simpa [aspAugmentedMatrix, h] using hd
      · simp [aspAugmentedMatrix, h]
  · intro g
    exact (hstab g).trans (asp_modular_rows_unique_lift b g)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
