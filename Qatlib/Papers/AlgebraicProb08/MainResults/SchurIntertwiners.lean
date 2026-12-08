/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpinFreeSim13.MainResults.WignerMatrixUnits
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Intertwiners and characters over the complex numbers

[ChildsVanDam2010], Appendix B, Theorems 4–6,
uses matrices in bases of irreducible representations. A rectangular intertwining matrix
vanishes for inequivalent representations; an endomorphism is scalar. The corresponding
character orthogonality relation is expressed with entrywise complex conjugation.
[Fixed preprint](https://arxiv.org/abs/0812.0380v1).
-/

public section

set_option autoImplicit false
open Matrix
open Qatlib.Papers.SpinFreeSim13.MainResults

namespace Qatlib.Papers.AlgebraicProb08.MainResults

variable {G : Type} [Group G] {d e : ℕ}

private noncomputable def matrixIntertwiner
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (E : G →* Matrix (Fin e) (Fin e) ℂ)
    (M : Matrix (Fin d) (Fin e) ℂ) (h : ∀ g, D g * M = M * E g) :
    Representation.IntertwiningMap (matrixRepresentation E) (matrixRepresentation D) where
  toLinearMap := Matrix.toLin' M
  isIntertwining' := fun g => by
    change Matrix.toLin' M ∘ₗ Matrix.toLin' (E g) = Matrix.toLin' (D g) ∘ₗ Matrix.toLin' M
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h]

/-- A rectangular matrix intertwining inequivalent complex irreducibles is zero. -/
theorem inequivalent_intertwiner_zero
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (E : G →* Matrix (Fin e) (Fin e) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    [Representation.IsIrreducible (matrixRepresentation E)]
    (hne : ¬ Nonempty ((matrixRepresentation E).Equiv (matrixRepresentation D)))
    (M : Matrix (Fin d) (Fin e) ℂ) (h : ∀ g, D g * M = M * E g) : M = 0 := by
  let L := matrixIntertwiner D E M h
  have hz : L = 0 := (Representation.IsIrreducible.bijective_or_eq_zero L).resolve_left
    (fun hb => hne ⟨L.ofBijective hb⟩)
  have hm := congrArg (fun A => A.toLinearMap) hz
  change Matrix.toLin' M = 0 at hm
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact hm

/-- A square matrix commuting with an irreducible complex matrix representation is a scalar. -/
theorem irreducible_commutant_scalar
    (D : G →* Matrix (Fin d) (Fin d) ℂ) [Representation.IsIrreducible (matrixRepresentation D)]
    (M : Matrix (Fin d) (Fin d) ℂ) (h : ∀ g, D g * M = M * D g) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let L := matrixIntertwiner D D M h
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := matrixRepresentation D)).surjective L
  refine ⟨c, Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_smul, map_one]
  exact (congrArg (fun A => A.toLinearMap) hc).symm

private theorem matrix_character {n : ℕ} (D : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) :
    (matrixRepresentation D).character g = (D g).trace := by
  change LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLin' (D g)) = (D g).trace
  exact Matrix.trace_toLin'_eq _

open scoped Classical in
/-- For unitary irreducible matrix representations the character inner product of
equation (B3) is one on isomorphic pairs and zero on inequivalent pairs. -/
theorem character_trace_orthogonality [Fintype G]
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (E : G →* Matrix (Fin e) (Fin e) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    [Representation.IsIrreducible (matrixRepresentation E)]
    (hD : ∀ g : G, D g⁻¹ = (D g)ᴴ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g, star ((D g).trace) * (E g).trace =
      if Nonempty ((matrixRepresentation D).Equiv (matrixRepresentation E)) then 1 else 0 := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero (α := G))
  have h := Representation.char_orthonormal (matrixRepresentation E) (matrixRepresentation D)
  simpa only [matrix_character, Nat.card_eq_fintype_card, hD, Matrix.trace_conjTranspose,
    mul_comm (E _).trace] using h

variable [Fintype G]

private noncomputable def twirl (D : G →* Matrix (Fin d) (Fin d) ℂ)
    (E : G →* Matrix (Fin e) (Fin e) ℂ) (M : Matrix (Fin d) (Fin e) ℂ) :
    Matrix (Fin d) (Fin e) ℂ := ∑ g, D g * M * E g⁻¹

private theorem twirl_intertwines (D : G →* Matrix (Fin d) (Fin d) ℂ)
    (E : G →* Matrix (Fin e) (Fin e) ℂ) (M : Matrix (Fin d) (Fin e) ℂ) (h : G) :
    D h * twirl D E M = twirl D E M * E h := by
  rw [twirl, Matrix.mul_sum, Matrix.sum_mul]
  have he := Equiv.sum_comp (Equiv.mulLeft h) (fun g => (D g * M * E g⁻¹) * E h)
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro g _
  change D h * (D g * M * E g⁻¹) = D (h * g) * M * E (h * g)⁻¹ * E h
  have hi : E h⁻¹ * E h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [map_mul, _root_.mul_inv_rev, Matrix.mul_assoc, hi, Matrix.mul_one]

private theorem sandwich_entry (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) (i j : Fin d) (a b : Fin e) :
    (A * Matrix.single j b (1 : ℂ) * Bᴴ) i a = A i j * star (B a b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp
  · intro k _ h
    rw [Matrix.mul_single_apply_of_ne 1 j b i k h, zero_mul]
  · simp

/-- The off-diagonal case of (B2): matrix entries of inequivalent irreducibles are
orthogonal for the uniform inner product on the group. -/
theorem inequivalent_coefficient_sum_zero
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (E : G →* Matrix (Fin e) (Fin e) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    [Representation.IsIrreducible (matrixRepresentation E)]
    (hne : ¬ Nonempty ((matrixRepresentation E).Equiv (matrixRepresentation D)))
    (hE : ∀ g : G, E g⁻¹ = (E g)ᴴ) (i j : Fin d) (a b : Fin e) :
    (∑ g, star (E g a b) * D g i j) = 0 := by
  let M : Matrix (Fin d) (Fin e) ℂ := Matrix.single j b 1
  have hz := inequivalent_intertwiner_zero D E hne (twirl D E M) (twirl_intertwines D E M)
  have he := congrArg (fun T : Matrix (Fin d) (Fin e) ℂ => T i a) hz
  simpa only [twirl, M, Matrix.sum_apply, hE, sandwich_entry, Matrix.zero_apply,
    mul_comm (D _ i j)] using he

/-- Within one irreducible representation, the normalized matrix coefficients satisfy the
two index Kronecker deltas in equation (B2). -/
theorem coefficient_sum_same (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (i j a b : Fin d) :
    ((d : ℂ) / Fintype.card G) * ∑ g, star (D g i j) * D g a b =
      if i = a ∧ j = b then 1 else 0 := by
  classical
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.single b j 1
  obtain ⟨c, hc⟩ := irreducible_commutant_scalar D (twirl D D M) (twirl_intertwines D D M)
  have htr : (twirl D D M).trace = (Fintype.card G : ℂ) * M.trace := by
    unfold twirl
    rw [Matrix.trace_sum]
    have hentry (g : G) : (D g * M * D g⁻¹).trace = M.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mul]
    simp [hentry, nsmul_eq_mul]
  have hdimension : (d : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt i.isLt
  have horder : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hcoef : c = (Fintype.card G : ℂ) * M.trace / d := (eq_div_iff hdimension).mpr htr
  have htrace : M.trace = if j = b then 1 else 0 := by
    by_cases h : j = b <;> simp [M, h, Ne.symm]
  have hentry := congrArg (fun T : Matrix (Fin d) (Fin d) ℂ => T a i) hc
  simp only [twirl, Matrix.sum_apply, M, hU, sandwich_entry] at hentry
  rw [show (∑ g, star (D g i j) * D g a b) = ∑ g, D g a b * star (D g i j) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, hentry, Matrix.smul_apply, smul_eq_mul,
    hcoef, htrace]
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.one_apply, ha, hb, Ne.symm, hdimension, horder, div_eq_mul_inv,
      mul_comm, mul_left_comm]

end Qatlib.Papers.AlgebraicProb08.MainResults
