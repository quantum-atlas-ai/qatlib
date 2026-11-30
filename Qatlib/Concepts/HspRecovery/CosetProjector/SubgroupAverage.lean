/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Orthogonal averaging over finite subgroups

A unitary matrix representation gives a self-adjoint idempotent by averaging over a
finite subgroup. Its image consists of the subgroup-fixed vectors. The statements
apply to individual irreducible Fourier blocks and also to reducible representations.
-/

open Matrix
open scoped BigOperators Matrix

namespace Qatlib.Concepts.HspRecovery.CosetProjector

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The matrix average of the action of a finite subgroup. -/
noncomputable def subgroupAverage (ρ : G →* Matrix ι ι ℂ) (H : Subgroup G) [Fintype H] :
    Matrix ι ι ℂ :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ (h : G)

/-- Left multiplication by a subgroup element permutes the terms of the average. -/
theorem mul_subgroupAverage (ρ : G →* Matrix ι ι ℂ) (H : Subgroup G) [Fintype H] (k : H) :
    ρ (k : G) * subgroupAverage ρ H = subgroupAverage ρ H := by
  unfold subgroupAverage
  rw [Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h => (map_mul ρ (k : G) (h : G)).symm

/-- Applying the subgroup average twice has the same effect as applying it once. -/
theorem subgroupAverage_idempotent (ρ : G →* Matrix ι ι ℂ) (H : Subgroup G) [Fintype H] :
    subgroupAverage ρ H * subgroupAverage ρ H = subgroupAverage ρ H := by
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_lhs => arg 1; unfold subgroupAverage
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [mul_subgroupAverage]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The conjugate transpose of a unitary representation matrix represents the inverse. -/
theorem conjTranspose_rep_eq_inv (ρ : G →* Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (g : G) :
    (ρ g)ᴴ = ρ g⁻¹ := by
  have hu : (ρ g)ᴴ * ρ g = 1 := Matrix.mem_unitaryGroup_iff'.mp (hρ g)
  have hi : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc
    (ρ g)ᴴ = (ρ g)ᴴ * (ρ g * ρ g⁻¹) := by rw [hi, mul_one]
    _ = ρ g⁻¹ := by rw [← mul_assoc, hu, one_mul]

/-- The average of a unitary representation is self-adjoint, hence an orthogonal projector. -/
theorem subgroupAverage_selfAdjoint (ρ : G →* Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (H : Subgroup G) [Fintype H] :
    (subgroupAverage ρ H)ᴴ = subgroupAverage ρ H := by
  unfold subgroupAverage
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [star_inv₀, star_natCast, conjTranspose_rep_eq_inv ρ hρ]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv H) _ _ fun _ => rfl

open scoped Classical Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of the average is zero for the zero projector and one otherwise. -/
theorem norm_subgroupAverage (ρ : G →* Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (H : Subgroup G) [Fintype H] :
    ‖subgroupAverage ρ H‖ = if subgroupAverage ρ H = 0 then 0 else 1 := by
  classical
  by_cases hz : subgroupAverage ρ H = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (subgroupAverage ρ H)
    rw [subgroupAverage_selfAdjoint ρ hρ, subgroupAverage_idempotent] at h
    exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr hz) (by simpa using h.symm))

/-- A vector is in the range of the subgroup average exactly when all subgroup elements fix it. -/
theorem mem_subgroupAverage_range_iff (ρ : G →* Matrix ι ι ℂ)
    (H : Subgroup G) [Fintype H] (v : ι → ℂ) :
    v ∈ LinearMap.range (subgroupAverage ρ H).mulVecLin ↔
      ∀ h : H, ρ (h : G) *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩ h
    change ρ (h : G) *ᵥ (subgroupAverage ρ H *ᵥ w) = subgroupAverage ρ H *ᵥ w
    rw [Matrix.mulVec_mulVec, mul_subgroupAverage]
  · intro hv
    refine ⟨v, ?_⟩
    change subgroupAverage ρ H *ᵥ v = v
    have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [subgroupAverage, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The trace of the subgroup average is the dimension of the subgroup-fixed space. -/
theorem trace_subgroupAverage (ρ : G →* Matrix ι ι ℂ) (H : Subgroup G) [Fintype H] :
    (subgroupAverage ρ H).trace = ((subgroupAverage ρ H).rank : ℂ) := by
  let P := subgroupAverage ρ H
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (subgroupAverage_idempotent ρ H)
  have htrace := (LinearMap.IsIdempotentElem.isProj_range P.toLin' h).trace
  have hrank : P.rank = Module.finrank ℂ (LinearMap.range P.mulVecLin) := rfl
  rw [← Matrix.toLin'_apply' P] at hrank
  rw [Matrix.trace_toLin'_eq, ← hrank] at htrace
  exact htrace

/-- Conjugating the subgroup conjugates the projector by the representation matrix. -/
theorem subgroupAverage_conj (ρ : G →* Matrix ι ι ℂ) (H : Subgroup G) [Fintype H]
    (x : G) [Fintype (H.map (MulAut.conj x).toMonoidHom)] :
    subgroupAverage ρ (H.map (MulAut.conj x).toMonoidHom) =
      ρ x * subgroupAverage ρ H * ρ x⁻¹ := by
  let e := H.equivMapOfInjective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective
  rw [subgroupAverage, subgroupAverage, ← Fintype.card_congr e.toEquiv,
    ← e.toEquiv.sum_comp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  change ρ (e h : G) = _
  rw [show (e h : G) = MulAut.conj x (h : G) from
    H.coe_equivMapOfInjective_apply _ _ h, MulAut.conj_apply, map_mul, map_mul]

end Qatlib.Concepts.HspRecovery.CosetProjector
