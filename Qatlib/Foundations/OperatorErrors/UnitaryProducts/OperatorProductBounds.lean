/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Operator-norm stability of chronological products

The norm is the induced operator norm of continuous complex-linear maps. A finite word acts in
increasing index order, so its last operator multiplies on the left. A common bound on the
factor norms gives the telescoping bound, with linear accumulation for contractions. On a
complex Hilbert space the unitary group uses both adjoint inverse identities. This includes
finite Euclidean spaces and square-summable configuration spaces. The estimates concern finite
words and give no infinite-product convergence or implementation cost bounds.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Qatlib.Foundations.OperatorErrors.UnitaryProducts

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Compose a finite family in increasing time order, using the identity for an empty word. -/
def chronologicalProduct : {n : ℕ} → (Fin n → H →L[ℂ] H) → H →L[ℂ] H
  | 0, _ => 1
  | n + 1, A => A (Fin.last n) * chronologicalProduct (fun i => A i.castSucc)

/-- An empty word acts as the identity. -/
@[simp] theorem chronologicalProduct_zero (A : Fin 0 → H →L[ℂ] H) :
    chronologicalProduct A = 1 := rfl

/-- The last operator acts on the output of all earlier operators. -/
theorem chronologicalProduct_succ {n : ℕ} (A : Fin (n + 1) → H →L[ℂ] H) :
    chronologicalProduct A = A (Fin.last n) * chronologicalProduct (fun i => A i.castSucc) := rfl

/-- Replacing both factors costs the sum of their operator errors weighted by the respective
unchanged factors in the two-term expansion. -/
theorem norm_mul_sub_mul_le (A B C D : H →L[ℂ] H) :
    ‖A * B - C * D‖ ≤ ‖A - C‖ * ‖B‖ + ‖C‖ * ‖B - D‖ := by
  have h : A * B - C * D = (A - C) * B + C * (B - D) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- If every factor has operator norm at most `Λ`, the norm of an `n`-step product is at most
`Λ ^ n`. The empty word is included, even on the zero space. -/
theorem norm_chronologicalProduct_le {n : ℕ} (A : Fin n → H →L[ℂ] H) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ i, ‖A i‖ ≤ Λ) : ‖chronologicalProduct A‖ ≤ Λ ^ n := by
  induction n with
  | zero => simpa only [chronologicalProduct_zero, pow_zero, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))
  | succ n ih =>
    rw [chronologicalProduct_succ, pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hA _) (ih _ fun i => hA i.castSucc) (norm_nonneg _) hΛ)

/-- The distance between two `n`-step products is bounded by the sum of the operator errors
times `Λ ^ (n - 1)` when both words have factor norms at most `Λ`. Empty products agree. -/
theorem norm_chronologicalProduct_sub_le {n : ℕ} (A B : Fin n → H →L[ℂ] H) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ i, ‖A i‖ ≤ Λ) (hB : ∀ i, ‖B i‖ ≤ Λ) :
    ‖chronologicalProduct A - chronologicalProduct B‖ ≤
      Λ ^ (n - 1) * ∑ i, ‖A i - B i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [chronologicalProduct_succ]
    | succ n =>
      let A' : Fin (n + 1) → H →L[ℂ] H := fun i => A i.castSucc
      let B' : Fin (n + 1) → H →L[ℂ] H := fun i => B i.castSucc
      let j := Fin.last (n + 1)
      rw [chronologicalProduct_succ, chronologicalProduct_succ, Fin.sum_univ_castSucc]
      change ‖A j * chronologicalProduct A' - B j * chronologicalProduct B'‖ ≤
        Λ ^ (n + 1) * ((∑ i, ‖A' i - B' i‖) + ‖A j - B j‖)
      calc
        _ ≤ ‖A j - B j‖ * ‖chronologicalProduct A'‖ +
            ‖B j‖ * ‖chronologicalProduct A' - chronologicalProduct B'‖ :=
          norm_mul_sub_mul_le _ _ _ _
        _ ≤ ‖A j - B j‖ * Λ ^ (n + 1) + Λ * (Λ ^ n * ∑ i, ‖A' i - B' i‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_chronologicalProduct_le A' hΛ
              (fun i => hA i.castSucc)) (norm_nonneg _))
            (mul_le_mul (hB j) (ih A' B' (fun i => hA i.castSucc) (fun i => hB i.castSucc))
              (norm_nonneg _) hΛ)
        _ = _ := by rw [pow_succ', mul_add, mul_assoc, add_comm, mul_comm (‖A j - B j‖)]

end NormedSpace

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary and its adjoint both have operator norm one on any nonzero complex Hilbert space. -/
theorem norm_unitary_and_adjoint [Nontrivial H] {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ = 1 ∧ ‖U.adjoint‖ = 1 :=
  ⟨CStarRing.norm_of_mem_unitary hU, CStarRing.norm_of_mem_unitary (Unitary.star_mem hU)⟩

/-- A unitary has operator norm at most one, also when the space is zero. -/
theorem norm_unitary_le_one {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 :=
  U.opNorm_le_bound zero_le_one fun x => by rw [U.norm_map_of_mem_unitary hU, one_mul]

/-- Common unitary operators before and after a replacement preserve its operator-norm error. -/
theorem norm_unitary_sandwich_sub (A B : H →L[ℂ] H) {L R : H →L[ℂ] H}
    (hL : L ∈ unitary (H →L[ℂ] H)) (hR : R ∈ unitary (H →L[ℂ] H)) :
    ‖L * A * R - L * B * R‖ = ‖A - B‖ := by
  rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ hR,
    CStarRing.norm_mem_unitary_mul _ hL]

/-- For a two-factor replacement, only the right original factor and the left replacement
factor need be unitary. The error is at most the sum of the two operator errors. -/
theorem norm_unitary_mul_sub_le (A B C D : H →L[ℂ] H)
    (hB : B ∈ unitary (H →L[ℂ] H)) (hC : C ∈ unitary (H →L[ℂ] H)) :
    ‖A * B - C * D‖ ≤ ‖A - C‖ + ‖B - D‖ := by
  calc
    _ ≤ ‖A - C‖ * ‖B‖ + ‖C‖ * ‖B - D‖ := norm_mul_sub_mul_le _ _ _ _
    _ ≤ ‖A - C‖ * 1 + 1 * ‖B - D‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_unitary_le_one hB) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_unitary_le_one hC) (norm_nonneg _))
    _ = _ := by rw [mul_one, one_mul]

/-- Two chronological words of unitary operators differ in operator norm by at most the sum
of their factor errors. -/
theorem norm_unitary_chronologicalProduct_sub_le {n : ℕ} (A B : Fin n → H →L[ℂ] H)
    (hA : ∀ i, A i ∈ unitary (H →L[ℂ] H)) (hB : ∀ i, B i ∈ unitary (H →L[ℂ] H)) :
    ‖chronologicalProduct A - chronologicalProduct B‖ ≤ ∑ i, ‖A i - B i‖ := by
  simpa using norm_chronologicalProduct_sub_le A B (Λ := 1) zero_le_one
    (fun i => norm_unitary_le_one (hA i)) (fun i => norm_unitary_le_one (hB i))

/-- A uniform per-factor operator-norm tolerance bounds the total error by word length times
that tolerance. -/
theorem norm_unitary_chronologicalProduct_sub_le_of_le {n : ℕ} (A B : Fin n → H →L[ℂ] H)
    (hA : ∀ i, A i ∈ unitary (H →L[ℂ] H)) (hB : ∀ i, B i ∈ unitary (H →L[ℂ] H))
    {ε : ℝ} (hε : ∀ i, ‖A i - B i‖ ≤ ε) :
    ‖chronologicalProduct A - chronologicalProduct B‖ ≤ (n : ℝ) * ε := by
  refine (norm_unitary_chronologicalProduct_sub_le A B hA hB).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ε := Finset.sum_le_sum fun i _ => hε i
    _ = _ := by simp

end HilbertSpace

end Qatlib.Foundations.OperatorErrors.UnitaryProducts
