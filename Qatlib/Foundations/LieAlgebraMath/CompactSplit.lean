/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Orthogonal splitting of compact Lie algebras

A positive inner product for which the adjoint action is skew makes every ideal split
orthogonally. The derived ideal is precisely the orthogonal complement of the center, and is
semisimple. A skew-Hermitian matrix representation gives the required identity for the real
trace pairing. See [ZhouAnLiu2026], Appendix E.1
([source](https://arxiv.org/html/2609.28888v1#A5.SS1)).
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.LieAlgebraMath.CompactSplit

open scoped BigOperators Matrix

section Metric

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The positive definite real inner product used for compact Lie algebra splitting. -/
structure InvariantMetric (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  /-- The real bilinear pairing. -/
  form : LinearMap.BilinForm ℝ L
  /-- Symmetry of the pairing. -/
  symmetric : ∀ x y : L, form x y = form y x
  /-- Every nonzero vector has positive squared length. -/
  positive : ∀ x : L, x ≠ 0 → 0 < form x x
  /-- Each adjoint action is skew for the pairing. -/
  invariant : form.lieInvariant L

private theorem metric_eq_zero (m : InvariantMetric L) {x : L} (hx : m.form x x = 0) : x = 0 := by
  by_contra h
  exact (m.positive x h).ne' hx

private theorem metric_refl (m : InvariantMetric L) : m.form.IsRefl :=
  fun x y h => (m.symmetric y x).trans h

private theorem metric_nondegenerate (m : InvariantMetric L) : m.form.Nondegenerate :=
  ⟨fun x h => metric_eq_zero m (h x), fun x h => metric_eq_zero m (h x)⟩

/-- The orthogonal complement of an ideal is again an ideal. -/
def orthogonalIdeal (m : InvariantMetric L) (I : LieIdeal ℝ L) : LieIdeal ℝ L :=
  LieAlgebra.InvariantForm.orthogonal m.form m.invariant I

/-- A subspace and its orthogonal complement for the positive metric form a direct sum. -/
theorem submodule_is_compl [FiniteDimensional ℝ L] (m : InvariantMetric L)
    (W : Submodule ℝ L) : IsCompl W (m.form.orthogonal W) := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (metric_refl m)).mpr
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [Submodule.mem_bot]
  exact metric_eq_zero m ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) x hx.1)

/-- A finite-dimensional ideal and its orthogonal ideal are complementary. -/
theorem ideal_is_compl [FiniteDimensional ℝ L] (m : InvariantMetric L) (I : LieIdeal ℝ L) :
    IsCompl I (orthogonalIdeal m I) := by
  rw [← LieSubmodule.isCompl_toSubmodule]
  exact submodule_is_compl m I.toSubmodule

/-- The orthogonal projection onto an ideal in the selected metric. -/
def idealProjection [FiniteDimensional ℝ L] (m : InvariantMetric L) (I : LieIdeal ℝ L) : L →ₗ[ℝ] L :=
  I.toSubmodule.projection (m.form.orthogonal I.toSubmodule) (submodule_is_compl m I.toSubmodule)

/-- The ideal spanned by commutators of the ambient Lie algebra. -/
def derivedIdeal (L : Type*) [LieRing L] [LieAlgebra ℝ L] : LieIdeal ℝ L :=
  ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆

/-- Each bracket lies in the derived ideal. -/
theorem lie_mem_derived (x y : L) : ⁅x, y⁆ ∈ derivedIdeal L :=
  LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- The vectors orthogonal to all commutators are exactly the center. -/
theorem derived_orthogonal_eq_center (m : InvariantMetric L) :
    m.form.orthogonal (derivedIdeal L).toSubmodule = (LieAlgebra.center ℝ L).toSubmodule := by
  ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hz y
    have ht := hz ⁅y, ⁅y, z⁆⁆ (lie_mem_derived y _)
    have hself := m.invariant y z ⁅y, z⁆
    rw [m.symmetric z, ht, neg_zero] at hself
    exact metric_eq_zero m hself
  · intro hz x hx
    have hs : (derivedIdeal L).toSubmodule ≤ LinearMap.ker (m.form z) := by
      unfold derivedIdeal
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨y, _, w, _, rfl⟩
      have ht := m.invariant y z w
      rw [hz y, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at ht
      exact LinearMap.mem_ker.mpr ht
    exact (m.symmetric x z).trans (LinearMap.mem_ker.mp (hs hx))

/-- In finite dimensions the center and the derived ideal give an orthogonal direct sum. -/
theorem center_is_compl_derived [FiniteDimensional ℝ L] (m : InvariantMetric L) :
    IsCompl (LieAlgebra.center ℝ L) (derivedIdeal L) := by
  rw [← LieSubmodule.isCompl_toSubmodule, ← derived_orthogonal_eq_center m]
  exact (submodule_is_compl m (derivedIdeal L).toSubmodule).symm

/-- Every abelian ideal lies in the center. -/
theorem abelian_ideal_le_center (m : InvariantMetric L) (I : LieIdeal ℝ L) [IsLieAbelian I] :
    I ≤ LieAlgebra.center ℝ L := by
  intro z hz
  refine (LieModule.mem_maxTrivSubmodule ℝ L L z).mpr fun x => ?_
  let zI : I := ⟨z, hz⟩
  let bI : I := ⟨⁅x, z⁆, I.lie_mem hz⟩
  have hb : ⁅z, ⁅x, z⁆⁆ = 0 := congrArg Subtype.val (trivial_lie_zero I I zI bI)
  have ht := m.invariant z x ⁅x, z⁆
  rw [hb, map_zero, neg_zero, ← lie_skew z x, map_neg, LinearMap.neg_apply, neg_eq_zero] at ht
  exact metric_eq_zero m ht

private def restrictMetric (m : InvariantMetric L) (I : LieIdeal ℝ L) : InvariantMetric I where
  form := m.form.restrict I.toSubmodule
  symmetric x y := m.symmetric x y
  positive x hx := m.positive x (fun h => hx (Subtype.ext h))
  invariant a x y := m.invariant a x y

private theorem semisimple_of_center_free [FiniteDimensional ℝ L] (m : InvariantMetric L)
    (hc : LieAlgebra.center ℝ L = ⊥) : LieAlgebra.IsSemisimple ℝ L := by
  apply LieAlgebra.InvariantForm.isSemisimple_of_nondegenerate m.form (metric_nondegenerate m)
    m.invariant (metric_refl m)
  intro I hI ha
  let _ := ha
  exact hI.ne_bot (le_bot_iff.mp ((abelian_ideal_le_center m I).trans hc.le))

/-- The derived ideal is semisimple, so its simple ideals give the noncentral summands. -/
theorem derived_is_semisimple [FiniteDimensional ℝ L] (m : InvariantMetric L) :
    LieAlgebra.IsSemisimple ℝ (derivedIdeal L) := by
  apply semisimple_of_center_free (restrictMetric m (derivedIdeal L))
  apply le_bot_iff.mp
  intro z hz
  have hz' := (LieModule.mem_maxTrivSubmodule ℝ (derivedIdeal L) (derivedIdeal L) z).mp hz
  have hzc : (z : L) ∈ LieAlgebra.center ℝ L := by
    refine (LieModule.mem_maxTrivSubmodule ℝ L L z).mpr fun x => ?_
    let K := (derivedIdeal L).toSubmodule
    let hK := submodule_is_compl m K
    let p := K.projection (m.form.orthogonal K) hK x
    have hx : x - p ∈ (LieAlgebra.center ℝ L).toSubmodule := by
      rw [← derived_orthogonal_eq_center m]
      exact K.sub_projection_mem hK x
    have h₁ : ⁅x - p, (z : L)⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L _).mp hx, neg_zero]
    have h₂ : ⁅p, (z : L)⁆ = 0 :=
      congrArg Subtype.val (hz' ⟨p, K.projection_apply_mem hK x⟩)
    have h₃ : ⁅x - p + p, (z : L)⁆ = 0 := by rw [add_lie, h₁, h₂, add_zero]
    rwa [sub_add_cancel] at h₃
  have hzo : (z : L) ∈ m.form.orthogonal (derivedIdeal L).toSubmodule := by
    rw [derived_orthogonal_eq_center m]
    exact hzc
  have hzero := LinearMap.BilinForm.mem_orthogonal_iff.mp hzo z z.property
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext (metric_eq_zero m hzero)

end Metric

section Matrices

variable {n : Type*} [Fintype n]

/-- The real trace inner product of two complex matrices in the same representation. -/
def traceInner (A B : Matrix n n ℂ) : ℝ := (Aᴴ * B).trace.re

/-- The real trace pairing is symmetric. -/
theorem trace_inner_comm (A B : Matrix n n ℂ) : traceInner A B = traceInner B A := by
  have he : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  unfold traceInner
  rw [he]
  exact Complex.conj_re _

/-- A nonzero matrix has positive squared length in the trace pairing. -/
theorem trace_inner_pos {A : Matrix n n ℂ} (hA : A ≠ 0) : 0 < traceInner A A := by
  have hentry : ∃ i j, A j i ≠ 0 := by
    by_contra hn
    apply hA
    apply Matrix.ext
    intro j i
    by_contra hentry
    exact hn ⟨i, j, by simpa using hentry⟩
  have hs : traceInner A A = ∑ i, ∑ j, Complex.normSq (A j i) := by
    simp only [traceInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simpa only [Complex.ofReal_re, starRingEnd_apply] using
      (congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := A j i))).symm
  rw [hs]
  obtain ⟨i, j, hij⟩ := hentry
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) ?_
  refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _) ?_⟩
  exact ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩

private theorem trace_inner_add_right (A B C : Matrix n n ℂ) :
    traceInner A (B + C) = traceInner A B + traceInner A C := by
  simp only [traceInner, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private theorem trace_inner_smul_right (a : ℝ) (A B : Matrix n n ℂ) :
    traceInner A (a • B) = a • traceInner A B := by
  rw [traceInner, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.reLm.map_smul a _

/-- Commutating by a skew-Hermitian matrix is skew for the real trace pairing. -/
theorem trace_inner_lie_skew (A B C : Matrix n n ℂ) (hA : Aᴴ = -A) :
    traceInner ⁅A, B⁆ C = -traceInner B ⁅A, C⁆ := by
  have hcyc : (A * (Bᴴ * C)).trace = (Bᴴ * (C * A)).trace :=
    Matrix.trace_mul_comm A (Bᴴ * C) |>.trans (congrArg Matrix.trace (Matrix.mul_assoc _ _ _))
  simp only [traceInner, Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_sub,
    Matrix.trace_neg, Complex.sub_re, Complex.neg_re, Matrix.mul_assoc, hcyc]
  linarith

variable [DecidableEq n]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The trace metric of a skew-Hermitian Lie representation is adjoint invariant. -/
theorem ad_invariant_of_trace_representation (ρ : L →ₗ⁅ℝ⁆ Matrix n n ℂ)
    (hskew : ∀ x, (ρ x)ᴴ = -(ρ x)) (Φ : LinearMap.BilinForm ℝ L)
    (hinner : ∀ x y, Φ x y = traceInner (ρ x) (ρ y)) : Φ.lieInvariant L := by
  intro a x y
  rw [hinner, hinner, ρ.map_lie a x, ρ.map_lie a y]
  exact trace_inner_lie_skew (ρ a) (ρ x) (ρ y) (hskew a)

/-- The real trace bilinear form pulled back along a matrix Lie representation. -/
def representationForm (ρ : L →ₗ⁅ℝ⁆ Matrix n n ℂ) : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ (fun x y => traceInner (ρ x) (ρ y))
    (by intro x y z; rw [map_add, trace_inner_comm _ (ρ z), trace_inner_add_right,
      trace_inner_comm (ρ z) (ρ x), trace_inner_comm (ρ z) (ρ y)])
    (by intro a x y; rw [map_smul, trace_inner_comm _ (ρ y), trace_inner_smul_right,
      trace_inner_comm (ρ y) (ρ x)])
    (by intro x y z; rw [map_add, trace_inner_add_right])
    (by intro a x y; rw [map_smul, trace_inner_smul_right])

/-- A faithful skew-Hermitian representation supplies the positive invariant trace metric. -/
def representationMetric (ρ : L →ₗ⁅ℝ⁆ Matrix n n ℂ) (hρ : Function.Injective ρ)
    (hskew : ∀ x, (ρ x)ᴴ = -(ρ x)) : InvariantMetric L where
  form := representationForm ρ
  symmetric x y := trace_inner_comm (ρ x) (ρ y)
  positive x hx := trace_inner_pos (A := ρ x) (fun hz => hx (hρ (hz.trans (map_zero ρ).symm)))
  invariant := ad_invariant_of_trace_representation ρ hskew (representationForm ρ) (fun _ _ => rfl)

/-- Orthogonal projection removes the trace pairing of the residual against the entire ideal. -/
theorem trace_projection_residual [FiniteDimensional ℝ L] (ρ : L →ₗ⁅ℝ⁆ Matrix n n ℂ)
    (m : InvariantMetric L) (hinner : ∀ x y, m.form x y = traceInner (ρ x) (ρ y)) (I : LieIdeal ℝ L)
    (x y : L) (hy : y ∈ I) :
    traceInner (ρ y) (ρ (x - idealProjection m I x)) = 0 := by
  rw [← hinner]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp
    (I.toSubmodule.sub_projection_mem (submodule_is_compl m I.toSubmodule) x) y hy

/-- The Lie closure of a finite family of matrix generators over the reals. -/
def generatedAlgebra (S : Finset (Matrix n n ℂ)) : LieSubalgebra ℝ (Matrix n n ℂ) :=
  LieSubalgebra.lieSpan ℝ _ (S : Set (Matrix n n ℂ))

/-- A bracket-closed subalgebra containing the generators contains their closure. -/
theorem generated_le (S : Finset (Matrix n n ℂ)) (K : LieSubalgebra ℝ (Matrix n n ℂ))
    (hK : ∀ A ∈ S, A ∈ K) : generatedAlgebra S ≤ K := LieSubalgebra.lieSpan_le.mpr hK

/-- The dimension of a generated real matrix Lie algebra is bounded by the ambient dimension. -/
theorem generated_finrank_le (S : Finset (Matrix n n ℂ)) :
    Module.finrank ℝ (generatedAlgebra S) ≤ 2 * (Fintype.card n) ^ 2 := by
  calc
    _ ≤ Module.finrank ℝ (Matrix n n ℂ) := (generatedAlgebra S).toSubmodule.finrank_le
    _ = _ := by
      rw [Module.finrank_matrix, Complex.finrank_real_complex, pow_two, Nat.mul_comm 2]

end Matrices

end Qatlib.Foundations.LieAlgebraMath.CompactSplit
