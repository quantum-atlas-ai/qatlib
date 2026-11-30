/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpinFreeSim13.CoeffModels
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Wigner matrix units from an irreducible representation

[Whitfield, *Spin-free quantum computational simulations and symmetry
adapted states*, arXiv:1306.1147v1](https://arxiv.org/pdf/1306.1147v1),
Eq. (9). The coefficient matrix is a genuine irreducible representation
in an orthonormal basis. Averaging a matrix over conjugation and applying
Schur's lemma gives the required coefficient orthogonality. Convolution
then proves the matrix-unit law on any ambient complex representation.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Matrix
open Qatlib.Papers.SpinFreeSim13.CoeffModels

namespace Qatlib.Papers.SpinFreeSim13.MainResults

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {d : ℕ}

/-- The column-vector representation associated to a matrix homomorphism. -/
def matrixRepresentation (D : G →* Matrix (Fin d) (Fin d) ℂ) :
    Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp D

private def conjugationSum (D : G →* Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, D g * T * D g⁻¹

omit [Fintype G] in
private theorem inverse_mul (D : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

private theorem conjugationSum_commute (D : G →* Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ) (h : G) :
    D h * conjugationSum D T = conjugationSum D T * D h := by
  have hconj : D h * conjugationSum D T * D h⁻¹ = conjugationSum D T := by
    unfold conjugationSum
    rw [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ g : G, D (h * g) * T * D (h * g)⁻¹ := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [map_mul, _root_.mul_inv_rev, mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun g => D g * T * D g⁻¹)
  have hmul := congrArg (fun M => M * D h) hconj
  simpa only [mul_assoc, inverse_mul, mul_one] using hmul

private theorem conjugationSum_trace (D : G →* Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ) :
    (conjugationSum D T).trace = (Fintype.card G : ℂ) * T.trace := by
  unfold conjugationSum
  rw [Matrix.trace_sum]
  calc
    _ = ∑ _g : G, T.trace := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.trace_mul_comm (D g * T) (D g⁻¹), ← mul_assoc, inverse_mul, one_mul]
    _ = _ := by simp [nsmul_eq_mul]

private theorem conjugationSum_eq_scalar (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (T : Matrix (Fin d) (Fin d) ℂ) (hd : (d : ℂ) ≠ 0) :
    conjugationSum D T = (((Fintype.card G : ℂ) * T.trace) / (d : ℂ)) •
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let L : Representation.IntertwiningMap (matrixRepresentation D) (matrixRepresentation D) :=
    { toLinearMap := Matrix.toLinAlgEquiv' (conjugationSum D T)
      isIntertwining' := fun g => by
        change Matrix.toLinAlgEquiv' (conjugationSum D T) * Matrix.toLinAlgEquiv' (D g) =
          Matrix.toLinAlgEquiv' (D g) * Matrix.toLinAlgEquiv' (conjugationSum D T)
        rw [← map_mul, ← map_mul, conjugationSum_commute] }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := matrixRepresentation D)).surjective L
  have hL := congrArg (fun A => A.toLinearMap) hc
  change c • (1 : Module.End ℂ (Fin d → ℂ)) =
    Matrix.toLinAlgEquiv' (conjugationSum D T) at hL
  have hscalar : conjugationSum D T = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_smul, map_one]
    exact hL.symm
  have htrace := congrArg Matrix.trace hscalar
  rw [conjugationSum_trace, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htrace
  rw [Fintype.card_fin] at htrace
  have hc' := (eq_div_iff hd).2 htrace.symm
  rw [hscalar, hc']

private def coefficient (D : G → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (g : G) : ℂ :=
  ((d : ℂ) * (Fintype.card G : ℂ)⁻¹) * star (D g i j)

private theorem wignerProj_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G → Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Module.End ℂ V)
    (i j : Fin d) (Ψ : V) :
    wignerProj D ρ i j Ψ = ∑ g : G, coefficient D i j g • ρ g Ψ := by
  simp only [wignerProj, Finset.smul_sum, smul_smul, coefficient]

private theorem conjugate_single_entry (A : Matrix (Fin d) (Fin d) ℂ)
    (a i k j : Fin d) :
    (A * Matrix.single k j (1 : ℂ) * Aᴴ : Matrix (Fin d) (Fin d) ℂ) a i =
      A a k * star (A i j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne 1 k j a b hb, zero_mul]
  · simp

private theorem coefficient_orthogonality (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (i j a k : Fin d) :
    (∑ g : G, coefficient D i j g * D g a k) = if i = a ∧ j = k then 1 else 0 := by
  let T := Matrix.single k j (1 : ℂ)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrace : T.trace = if j = k then 1 else 0 := by
    by_cases h : j = k <;> simp [T, h, Ne.symm]
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a i)
    (conjugationSum_eq_scalar D T hd)
  change (conjugationSum D T) a i =
    ((((Fintype.card G : ℂ) * T.trace) / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) a i at hentry
  simp only [conjugationSum, Matrix.sum_apply, hU, T, conjugate_single_entry] at hentry
  calc
    _ = ((d : ℂ) * (Fintype.card G : ℂ)⁻¹) * ∑ g : G, D g a k * star (D g i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      unfold coefficient
      ring
    _ = _ := by
      rw [hentry, Matrix.smul_apply, smul_eq_mul, htrace]
      by_cases ha : i = a <;> by_cases hk : j = k <;>
        simp [Matrix.one_apply, ha, Ne.symm, hk, hd, hG, div_eq_mul_inv,
          mul_left_comm, mul_comm]

private theorem coefficient_convolution (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (i j k l : Fin d) (t : G) :
    (∑ g : G, coefficient D i j g * coefficient D k l (g⁻¹ * t)) =
      if j = k then coefficient D i l t else 0 := by
  have htranslate (g : G) : coefficient D k l (g⁻¹ * t) =
      ∑ a : Fin d, D g a k * coefficient D a l t := by
    unfold coefficient
    rw [map_mul, hU, Matrix.mul_apply, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [star_mul, Matrix.conjTranspose_apply, star_star]
    ring
  simp_rw [htranslate, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, coefficient_orthogonality D hU]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk]

/-- The Wigner operators of Eq. (9) multiply as matrix units of the chosen
irreducible representation. The ambient action need only be a group representation. -/
theorem wignerProj_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (ρ : G →* Module.End ℂ V)
    (i j k l : Fin d) (Ψ : V) :
    wignerProj D ρ i j (wignerProj D ρ k l Ψ) =
      if j = k then wignerProj D ρ i l Ψ else 0 := by
  simp only [wignerProj_eq_sum, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hreindex (g : G) :
      (∑ h : G, (coefficient D i j g * coefficient D k l h) • ρ g (ρ h Ψ)) =
        ∑ t : G, (coefficient D i j g * coefficient D k l (g⁻¹ * t)) • ρ t Ψ := by
    symm
    calc
      _ = ∑ h : G, (coefficient D i j g * coefficient D k l (g⁻¹ * (g * h))) •
          ρ (g * h) Ψ := (Equiv.sum_comp (Equiv.mulLeft g) _).symm
      _ = _ := by simp [map_mul, Module.End.mul_apply]
  simp_rw [hreindex]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, coefficient_convolution D hU]
  by_cases h : j = k <;> simp [h]

/-- The diagonal Wigner operators for the chosen irrep sum to an idempotent. -/
theorem wigner_diagonal_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (ρ : G →* Module.End ℂ V) (Ψ : V) :
    (∑ i : Fin d, wignerProj D ρ i i (∑ j : Fin d, wignerProj D ρ j j Ψ)) =
      ∑ i : Fin d, wignerProj D ρ i i Ψ := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [wignerProj_eq_sum D ρ i i (∑ j : Fin d, wignerProj D ρ j j Ψ),
    map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← wignerProj_eq_sum, wignerProj_mul D hU]
  simp

/-- The character-weighted group sum using the trace of the coefficient representation. -/
def wignerCharacterProjection {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Module.End ℂ V) (Ψ : V) : V :=
  ((d : ℂ) * (Fintype.card G : ℂ)⁻¹) • ∑ g : G, star (D g).trace • ρ g Ψ

/-- Summing the diagonal Wigner operators depends only on the character. -/
theorem wignerCharacterProjection_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Module.End ℂ V) (Ψ : V) :
    wignerCharacterProjection D ρ Ψ = ∑ i : Fin d, wignerProj D ρ i i Ψ := by
  simp only [wignerCharacterProjection, wignerProj_eq_sum, coefficient, Matrix.trace,
    star_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The trace-weighted Wigner sum is idempotent on any ambient representation. -/
theorem wignerCharacterProjection_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ)
    [Representation.IsIrreducible (matrixRepresentation D)]
    (hU : ∀ g : G, D g⁻¹ = (D g)ᴴ) (ρ : G →* Module.End ℂ V) (Ψ : V) :
    wignerCharacterProjection D ρ (wignerCharacterProjection D ρ Ψ) =
      wignerCharacterProjection D ρ Ψ := by
  simp only [wignerCharacterProjection_eq_sum, wigner_diagonal_idempotent D hU]

/-- The character-weighted projection commutes with every ambient group action. -/
theorem wignerCharacterProjection_commute {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : G →* Matrix (Fin d) (Fin d) ℂ) (ρ : G →* Module.End ℂ V) (h : G) (Ψ : V) :
    wignerCharacterProjection D ρ (ρ h Ψ) = ρ h (wignerCharacterProjection D ρ Ψ) := by
  have htrace (g : G) : (D (h * g * h⁻¹)).trace = (D g).trace := by
    rw [map_mul, map_mul, Matrix.trace_mul_comm (D h * D g) (D h⁻¹), ← mul_assoc,
      inverse_mul, one_mul]
  unfold wignerCharacterProjection
  simp only [map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
  congr 1
  calc
    (∑ g : G, star (D g).trace • ρ (g * h) Ψ) =
        ∑ g : G, star (D (h * g * h⁻¹)).trace • ρ ((h * g * h⁻¹) * h) Ψ :=
      (Equiv.sum_comp ((Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)) _).symm
    _ = ∑ g : G, star (D g).trace • ρ (h * g) Ψ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [htrace, mul_assoc (h * g), inv_mul_cancel, mul_one]

end
end Qatlib.Papers.SpinFreeSim13.MainResults
