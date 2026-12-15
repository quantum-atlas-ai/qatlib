/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspAugmentedKernel
public import Qatlib.Concepts.Execution.Encoding.IntWordFraming.WordFraming.FourierRecovery

@[expose] public section

/-!
# Exact generators from the bounded modular input

[Kitaev1995], Section 4. The existing rectangular Smith reduction
computes right transformation columns. Taking the columns
corresponding to zero columns of the Smith matrix yields an
integer kernel generating family. Projecting from the augmented
system gives generators of the true action stabilizer.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Return the right transformation column for each free Smith
coordinate and zero at each constrained coordinate. -/
def aspSmithKernelColumn {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ) (j : Fin s) :
    Fin s → ℤ :=
  let d := rectangularSmith A
  if ∀ i, d.value i j = 0 then d.right.col j else 0

/-- Every column returned by the existing Smith reduction is an
integer kernel vector of the original matrix. -/
theorem asp_smith_kernel_column {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ) (j : Fin s) :
    A *ᵥ aspSmithKernelColumn A j = 0 := by
  let d := rectangularSmith A
  obtain ⟨hA,_,hL,_,_⟩ := rectangularSmith_encodes A
  change d.value = d.left * A * d.right at hA
  change d.leftInverse * d.left = 1 at hL
  change A *ᵥ (if ∀ i, d.value i j = 0 then d.right.col j else 0) = 0
  split_ifs with h
  · have hleft : d.leftInverse * d.value = A * d.right := by
      rw [hA]
      simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
    have hz : d.value *ᵥ Pi.single j (1 : ℤ) = 0 := by
      rw [Matrix.mulVec_single_one]
      funext i
      exact h i
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, ← hleft,
      ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  · exact Matrix.mulVec_zero _

/-- The selected columns span the entire integer kernel, with an
explicit coefficient family from the right inverse. -/
theorem asp_smith_kernel_columns_exact {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ)
    (x : Fin s → ℤ) :
    A *ᵥ x = 0 ↔ ∃ f : Fin s → ℤ, ∑ j, f j • aspSmithKernelColumn A j = x := by
  let d := rectangularSmith A
  constructor
  · intro hx
    let y := d.rightInverse *ᵥ x
    obtain ⟨hA,_,_,hR,_⟩ := rectangularSmith_encodes A
    have hr : d.right *ᵥ y = x := by
      unfold y
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    have hz : d.value *ᵥ y = 0 := by
      rw [hA, ← Matrix.mulVec_mulVec, hr, ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_zero]
    have hf := rectangularSmith_form A
    have hy (j : Fin s) (hj : ¬ ∀ i, d.value i j = 0) : y j = 0 := by
      push Not at hj
      obtain ⟨i,hi⟩ := hj
      have he : i.val = j.val := Classical.byContradiction fun h =>
        hi (SmithForm_offDiagonal d.value hf i j h)
      have hidx : (⟨i.val, by omega⟩ : Fin s) = j := Fin.ext he
      have hv := congrFun hz i
      rw [SmithForm_mulVec_coordinate d.value hf y i, dite_eq_left (by omega : i.val < s),
        hidx] at hv
      exact (mul_eq_zero.mp hv).resolve_left hi
    refine ⟨y, ?_⟩
    rw [← hr]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : ∀ i, d.value i j = 0
    · change y j * (if ∀ i, d.value i j = 0 then d.right.col j else 0) i =
        d.right i j * y j
      rw [ite_eq_left hj]
      exact mul_comm _ _
    · rw [hy j hj, zero_mul, mul_zero]
  · rintro ⟨f,rfl⟩
    change A.mulVecLin (∑ j, f j • aspSmithKernelColumn A j) = 0
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, asp_smith_kernel_column, smul_zero, Finset.sum_const_zero]

/-- The augmented matrix in the rectangular index type used by the
locked Smith reduction. -/
def aspSmithInput {k m : ℕ} (b : Fin m → Fin k → ℚ) : Matrix (Fin m) (Fin (k+m)) ℤ :=
  (aspAugmentedMatrix b).submatrix id finSumFinEquiv.symm

/-- Moving to rectangular column indices preserves every augmented
matrix-vector product. -/
theorem asp_smith_input_mulVec {k m : ℕ} (b : Fin m → Fin k → ℚ) (x : Fin (k+m) → ℤ) :
    aspSmithInput b *ᵥ x = aspAugmentedMatrix b *ᵥ (x ∘ finSumFinEquiv) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, aspSmithInput, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact (Fintype.sum_equiv finSumFinEquiv
    (fun j => aspAugmentedMatrix b i j * x (finSumFinEquiv j))
    (fun j => aspAugmentedMatrix b i (finSumFinEquiv.symm j) * x j)
    (fun j => by rw [Equiv.symm_apply_apply])).symm

/-- The calculated stabilizer generators are the original lattice
coordinates of the free columns produced by Smith reduction. -/
def aspComputedStabilizerGenerators {k m : ℕ} (b : Fin m → Fin k → ℚ) (j : Fin (k+m)) :
    AspLattice k :=
  fun i => aspSmithKernelColumn (aspSmithInput b) j (finSumFinEquiv (.inl i))

/-- The calculated integer columns generate exactly the solutions
of the input modular rows. -/
theorem asp_computed_modular_rows_exact {k m : ℕ} (b : Fin m → Fin k → ℚ) (g : AspLattice k) :
    (∀ i, (aspRowModulus b : ℤ) ∣ ∑ j, g j * aspModularRow b i j) ↔
      ∃ f : Fin (k+m) → ℤ, ∑ j, f j • aspComputedStabilizerGenerators b j = g := by
  constructor
  · intro hg
    obtain ⟨w,hw,_⟩ := (asp_modular_rows_unique_lift b g).1 hg
    let x : Fin (k+m) → ℤ := Sum.elim g w ∘ finSumFinEquiv.symm
    have hx : aspSmithInput b *ᵥ x = 0 := by
      rw [asp_smith_input_mulVec]
      have he : x ∘ finSumFinEquiv = Sum.elim g w := by
        funext u
        simp [x]
      rw [he]
      exact hw
    obtain ⟨f,hf⟩ := (asp_smith_kernel_columns_exact _ _).1 hx
    refine ⟨f, ?_⟩
    funext i
    have hfi := congrFun hf (finSumFinEquiv (Sum.inl i))
    simpa only [aspComputedStabilizerGenerators, Finset.sum_apply, Pi.smul_apply,
      x, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using hfi
  · rintro ⟨f,hf⟩
    let x := ∑ j, f j • aspSmithKernelColumn (aspSmithInput b) j
    have hx := (asp_smith_kernel_columns_exact (aspSmithInput b) x).2 ⟨f,rfl⟩
    let w : Fin m → ℤ := fun i => x (finSumFinEquiv (Sum.inr i))
    have hl : x ∘ finSumFinEquiv = Sum.elim g w := by
      funext u
      cases u with
      | inl i =>
        have hfi := congrFun hf i
        simpa only [aspComputedStabilizerGenerators, Finset.sum_apply, Pi.smul_apply,
          x, Function.comp_apply, Sum.elim_inl] using hfi
      | inr i => rfl
    rw [asp_smith_input_mulVec, hl] at hx
    intro i
    refine ⟨w i, ?_⟩
    have hi := congrFun hx i
    rw [asp_augmented_matrix_row] at hi
    exact sub_eq_zero.mp hi

/-- Given a generating family of physically decoded characters,
the computed columns span exactly the actual source stabilizer.
The existing Smith routine acts on the explicit augmented matrix. -/
theorem asp_computed_stabilizer_exact {k m n : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (e : I ↪ Reg n) (χ : Fin m → AddChar (AspSourceQuotient k a) ℂ)
    (hgen : AddSubgroup.closure (Set.range χ) = ⊤) (g : AspLattice k) :
    let b := fun i j => aspSourceCharacterLabel a (χ i) j
    g +ᵥ a = a ↔ ∃ f : Fin (k+m) → ℤ, ∑ j, f j • aspComputedStabilizerGenerators b j = g := by
  let b := fun i j => aspSourceCharacterLabel a (χ i) j
  have h := (asp_source_modular_stabilizer a e χ hgen).2.2.2.1
  exact (h g).trans (asp_computed_modular_rows_exact b g)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
