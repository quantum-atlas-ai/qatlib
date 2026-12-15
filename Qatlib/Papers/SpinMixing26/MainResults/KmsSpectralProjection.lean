/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Spectra.DirichletForm.KmsDirichlet.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Spectral conditional expectation for a KMS-orthonormal family

The finite sum in [BergamaschiChen2026], Lemma III.1, Equation (3.1),
is the KMS orthogonal projection onto the span of the supplied family.
Containment of two such spans gives the composition law of Lemma III.2.
Definition III.2 characterizes spectral conditional expectations by KMS detailed
balance, unitality, and a spectrum contained in the real interval `[0, 1]`.

[Versioned source](https://arxiv.org/pdf/2510.08533v2)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SpinMixing26.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators Classical

variable {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The genuine KMS trace pairing is complex-linear in its right argument. -/
private theorem kms_smul_right (ρ X Y : Operator D) (z : ℂ) :
    kmsInner ρ X (z • Y) = z * kmsInner ρ X Y := by
  simp only [kmsInner, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Equation (3.1) of [BergamaschiChen2026] as a linear map on finite-dimensional operators. -/
def kmsProjection (ρ : Operator D) (B : ι → Operator D) : Operator D →ₗ[ℂ] Operator D where
  toFun Y := ∑ i, kmsInner ρ (B i) Y • B i
  map_add' Y Z := by simp only [kmsInner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' z Y := by simp only [RingHom.id_apply, kms_smul_right, mul_smul, Finset.smul_sum]

/-- An orthonormal family's projection fixes each of its proposed basis vectors. -/
theorem kms_projection_basis (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0)
    (j : ι) : kmsProjection ρ B (B j) = B j := by
  change (∑ i, kmsInner ρ (B i) (B j) • B i) = B j
  simp [hB, ite_smul]

/-- The projection lies in the complex span of its input family. -/
theorem kms_projection_mem_span (ρ X : Operator D) (B : ι → Operator D) :
    kmsProjection ρ B X ∈ Submodule.span ℂ (Set.range B) := by
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- An orthonormal family's projection fixes every operator in its span. -/
theorem kms_projection_fixes_span (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0)
    {X : Operator D} (hX : X ∈ Submodule.span ℂ (Set.range B)) :
    kmsProjection ρ B X = X := by
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨i, rfl⟩ := hY
    exact kms_projection_basis ρ B hB i
  | zero => exact map_zero _
  | add Y Z _ _ hY hZ => rw [map_add, hY, hZ]
  | smul z Y _ hY => rw [map_smul, hY]

/-- The range is exactly the operator subspace spanned by the orthonormal family. -/
theorem kms_projection_range (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0) :
    LinearMap.range (kmsProjection ρ B) = Submodule.span ℂ (Set.range B) := by
  apply le_antisymm
  · rintro X ⟨Y, rfl⟩
    exact kms_projection_mem_span ρ Y B
  · intro X hX
    exact ⟨X, kms_projection_fixes_span ρ B hB hX⟩

/-- Containment of operator spans gives the ordered composition law of
[BergamaschiChen2026], Equation (3.3). -/
theorem kms_projection_consistency (ρ : Operator D) (B : ι → Operator D)
    (C : κ → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0)
    (hCB : Submodule.span ℂ (Set.range C) ≤ Submodule.span ℂ (Set.range B)) :
    (kmsProjection ρ B).comp (kmsProjection ρ C) = kmsProjection ρ C := by
  apply LinearMap.ext
  intro X
  exact kms_projection_fixes_span ρ B hB (hCB (kms_projection_mem_span ρ X C))

/-- The projection is idempotent. -/
theorem kms_projection_idempotent (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0) :
    IsIdempotentElem (kmsProjection ρ B) :=
  kms_projection_consistency ρ B B hB le_rfl

/-- If the orthonormal family includes the identity, the map is unital. -/
theorem kms_projection_unital (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0)
    (j : ι) (hj : B j = 1) : kmsProjection ρ B 1 = 1 := by
  rw [← hj, kms_projection_basis ρ B hB]

/-- The spectrum of the explicit conditional expectation is contained in zero and one. -/
theorem kms_projection_spectrum (ρ : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0) :
    spectrum ℂ (kmsProjection ρ B) ⊆ ({0, 1} : Set ℂ) :=
  (kms_projection_idempotent ρ B hB).spectrum_subset ℂ

/-- The projection satisfies KMS detailed balance as in [BergamaschiChen2026], Equation (3.2). -/
theorem kms_projection_detailed_balance (ρ X Y : Operator D) (B : ι → Operator D) :
    kmsInner ρ (kmsProjection ρ B Y) X = kmsInner ρ Y (kmsProjection ρ B X) := by
  rw [kmsInner_conjSym ρ (kmsProjection ρ B Y) X]
  change star (kmsInner ρ X (∑ i, kmsInner ρ (B i) Y • B i)) =
    kmsInner ρ Y (∑ i, kmsInner ρ (B i) X • B i)
  rw [kmsInner_sum_right, kmsInner_sum_right, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kms_smul_right, kms_smul_right, star_mul,
    ← kmsInner_conjSym ρ Y (B i), ← kmsInner_conjSym ρ (B i) X]

/-- The difference between an operator and its projection is KMS orthogonal to the span. -/
theorem kms_projection_residual (ρ X : Operator D) (B : ι → Operator D)
    (hB : ∀ i j, kmsInner ρ (B i) (B j) = if i = j then 1 else 0)
    {Y : Operator D} (hY : Y ∈ Submodule.span ℂ (Set.range B)) :
    kmsInner ρ Y (X - kmsProjection ρ B X) = 0 := by
  rw [kmsInner_sub_right, ← kms_projection_detailed_balance,
    kms_projection_fixes_span ρ B hB hY, sub_self]

end Qatlib.Papers.SpinMixing26.MainResults
