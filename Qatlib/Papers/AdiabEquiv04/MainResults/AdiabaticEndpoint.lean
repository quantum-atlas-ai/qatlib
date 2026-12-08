/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.Reduction
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh

@[expose] public section

/-!
# From the wave operator to the phase-adjusted state error

If the adiabatic comparison transports the initial ground space to a
rank-one final ground space, the operator norm of the wave error controls
the Euclidean state error up to phase, as used in [AharonovEtAl2007Adiabatic],
Claim 3.9.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabBounds06.MainResults
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Scaling a coordinate vector by a complex number multiplies its squared
norm by the squared modulus of that scalar. -/
private theorem coordinate_normSq_smul {n : ℕ} (z : ℂ) (x : Vector (Fin n)) :
    normSq (z • x) = Complex.normSq z * normSq x := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

/-- Two normalized coordinate vectors fixed by the same rank-one matrix
agree up to a complex scalar of squared modulus one. -/
theorem phase_eq_of_rank_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (hRank : P.rank = 1) (x y : Vector (Fin n))
    (hx : IsNormalized x) (hy : IsNormalized y)
    (hPx : P *ᵥ x = x) (hPy : P *ᵥ y = y) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z • x = y := by
  let S := LinearMap.range P.mulVecLin
  let u : S := ⟨x, ⟨x, hPx⟩⟩
  let v : S := ⟨y, ⟨y, hPy⟩⟩
  have hu : u ≠ 0 := by
    intro h
    have hzero : x = 0 := congrArg Subtype.val h
    have hx0 : normSq x = 0 := by simp [hzero, normSq]
    exact zero_ne_one (hx0.symm.trans hx)
  have hspan : Submodule.span ℂ ({u} : Set S) = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_le le_top ?_
    rw [finrank_span_singleton hu, finrank_top]
    exact le_of_eq hRank
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (show v ∈ Submodule.span ℂ {u} by
    rw [hspan]
    exact Submodule.mem_top)
  have hxy : z • x = y := congrArg Subtype.val hz
  have hz1 : Complex.normSq z = 1 := by
    change normSq x = 1 at hx
    change normSq y = 1 at hy
    rw [← hxy, coordinate_normSq_smul, hx, mul_one] at hy
    exact hy
  exact ⟨z, hz1, hxy⟩

/-- The distance from a coordinate vector to zero is its Euclidean norm
after equipping the coordinate representation with the L² norm. -/
private theorem coordinate_sqrt_normSq {n : ℕ} (x : Vector (Fin n)) :
    Real.sqrt (normSq x) = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ := by
  have h : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ ^ 2 = normSq x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSq, Complex.sq_norm]
    rfl
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Comparing a propagator with a unitary that moves an initial vector
into the normalized final ground line bounds the phase-adjusted error
by the norm of the wave operator minus the identity. -/
theorem phase_close_of_wave_operator {n : ℕ}
    (U W P₀ P₁ : Matrix (Fin n) (Fin n) ℂ) (hW : W ∈ unitaryGroup (Fin n) ℂ)
    (hRank : P₁.rank = 1) (hTransport : W * P₀ = P₁ * W)
    (x y : Vector (Fin n)) (hx : IsNormalized x) (hy : IsNormalized y)
    (hPx : P₀ *ᵥ x = x) (hPy : P₁ *ᵥ y = y) :
    PhaseClose (U *ᵥ x) y ‖Wᴴ * U - 1‖ := by
  have hWx : IsNormalized (W *ᵥ x) := (normSq_isometry W (unitary_conjTranspose_mul hW) x).trans hx
  have hPWx : P₁ *ᵥ (W *ᵥ x) = W *ᵥ x := by
    rw [mulVec_mulVec, ← hTransport, ← mulVec_mulVec, hPx]
  obtain ⟨z, hz, hzy⟩ := phase_eq_of_rank_one P₁ hRank (W *ᵥ x) y hWx hy hPWx hPy
  refine ⟨z, hz, ?_⟩
  have hDistance : l2Dist (z • (U *ᵥ x)) y = Real.sqrt (normSq ((U - W) *ᵥ x)) := by
    rw [← hzy, l2Dist, ← smul_sub, coordinate_normSq_smul, hz, one_mul, sub_mulVec]
  have hxNorm : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ = 1 := by
    rw [← coordinate_sqrt_normSq, show normSq x = 1 from hx, Real.sqrt_one]
  have hOp : U - W = W * (Wᴴ * U - 1) := by
    rw [mul_sub, ← mul_assoc, unitary_mul_conjTranspose hW, one_mul, mul_one]
  calc
    l2Dist (z • (U *ᵥ x)) y = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((U - W) *ᵥ x)‖ := by
      rw [hDistance, coordinate_sqrt_normSq]
    _ ≤ ‖U - W‖ * ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ := (U - W).l2_opNorm_mulVec _
    _ = ‖Wᴴ * U - 1‖ := by
      rw [hxNorm, mul_one, hOp, CStarRing.norm_mem_unitary_mul _ hW]

end Qatlib.Papers.AdiabEquiv04.MainResults
