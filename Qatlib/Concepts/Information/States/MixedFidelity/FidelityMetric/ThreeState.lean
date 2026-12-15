/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelity
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# A three-state bound for root fidelity

[MarriottWatrous2005], Lemma 5.3, bounds the sum of squared fidelities to a common
density operator. Fix the square-root purification of that common state and
optimize the two remaining purifications independently in the same environment.
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- The sum of squared projection amplitudes onto two unit vectors is bounded
by one plus their mutual overlap. -/
theorem two_unit_projections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y z : E) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    ‖inner ℂ x z‖^2 + ‖inner ℂ y z‖^2 ≤ 1 + ‖inner ℂ x y‖ := by
  let a := inner ℂ x z
  let b := inner ℂ y z
  let s := ‖a‖^2+‖b‖^2
  let w := a • x + b • y
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hi : inner ℂ w z = (s : ℂ) := by
    simp only [w, inner_add_left, inner_smul_left]
    change (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = _
    rw [RCLike.conj_mul, RCLike.conj_mul]
    push_cast [s]
    rfl
  have hsw : ‖inner ℂ w z‖ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
  rw [hi, Complex.norm_real, Real.norm_of_nonneg hs, hz, mul_one] at hsw
  have hcross := Complex.re_le_norm (inner ℂ (a • x) (b • y))
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj] at hcross
  have hn := norm_add_sq (𝕜 := ℂ) (a • x) (b • y)
  rw [norm_smul,norm_smul,hx,hy,mul_one,mul_one] at hn
  have hab : 2*‖a‖*‖b‖ ≤ s := by dsimp [s]; nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have hw : ‖w‖^2 ≤ s*(1+‖inner ℂ x y‖) := by
    dsimp [w]; rw [hn,inner_smul_left,inner_smul_right]
    dsimp [s] at *
    nlinarith [mul_le_mul_of_nonneg_right hab (norm_nonneg (inner ℂ x y))]
  change s ≤ _
  rcases hs.eq_or_lt with h|h
  · rw [← h]; positivity
  · exact (mul_le_mul_iff_right₀ h).mp (by
      calc
        s*s ≤ ‖w‖^2 := by nlinarith [sq_le_sq' (by linarith : -‖w‖ ≤ s) hsw]
        _ ≤ _ := hw)

/-- The square-root purification of a density operator. -/
noncomputable def rootState {D : ℕ} (σ : Operator D) : QState (Fin D × Fin D) :=
  fun q => CFC.sqrt σ q.1 q.2

/-- Keeping the first purification fixed at its square root, a second
purification can attain root fidelity on the same square ancillary register. -/
theorem fixed_root_attainment {D : ℕ} {σ ρ : Operator D}
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) :
    IsPurification (rootState σ) σ ∧ ∃ φ : QState (Fin D × Fin D),
      IsPurification φ ρ ∧ ‖Qatlib.Foundations.PureStateMath.Inner (rootState σ) φ‖ = Froot σ ρ := by
  let R := CFC.sqrt σ
  let S := CFC.sqrt ρ
  have hR : Rᴴ=R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).1
  have hS : Sᴴ=S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
  have hRR : R*R=σ := CFC.sqrt_mul_sqrt_self σ hσ.1.nonneg
  have hSS : S*S=ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hroot : IsPurification (rootState σ) σ :=
    isPurification_of_amplitude_gram hσ.2 R (by rw [hR,hRR])
  obtain ⟨U,hmax⟩ := (Matrix.traceNorm_eq_max_re_tr_U (R*S)).1
  have hU : U.val * U.valᴴ = (1 : Operator D) := by
    ext i j
    by_cases h : i=j <;>
      simpa [Matrix.star_eq_conjTranspose, Matrix.one_apply, h] using
        congrFun (congrFun U.property.2 i) j
  let Y := S * U.val
  have hY : Y*Yᴴ=ρ := by
    dsimp [Y]
    rw [Matrix.conjTranspose_mul,hS,Matrix.mul_assoc,← Matrix.mul_assoc U.val,hU,Matrix.one_mul,hSS]
  let φ : QState (Fin D × Fin D) := fun q => Y q.1 q.2
  have hφ := isPurification_of_amplitude_gram hρ.2 Y hY
  refine ⟨hroot,φ,hφ,le_antisymm (purification_overlap_le_froot le_rfl hroot hφ) ?_⟩
  have hi : Qatlib.Foundations.PureStateMath.Inner (rootState σ) φ = (Rᴴ*Y).trace := by
    simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rootState, φ]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hi]
  change Matrix.traceNorm (R*S) ≤ ‖(Rᴴ*Y).trace‖
  rw [hR,show R*Y = (R*S)*U.val from (Matrix.mul_assoc _ _ _).symm,
    Matrix.trace_mul_comm (R*S) U.val,← hmax]
  exact Complex.re_le_norm _

/-- For all three density operators, the sum of squared root fidelities to
the middle state is at most one plus the root fidelity of the outer states. -/
theorem three_state_fidelity {D : ℕ} {ρ σ ξ : Operator D}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) (hξ : IsDensityOperator ξ) :
    Froot ρ σ^2 + Froot σ ξ^2 ≤ 1 + Froot ρ ξ := by
  obtain ⟨hmid,x,hx,hxs⟩ := fixed_root_attainment hσ hρ
  obtain ⟨_,y,hy,hys⟩ := fixed_root_attainment hσ hξ
  have h := two_unit_projections (toEuclidean_fromVec x) (toEuclidean_fromVec y)
    (toEuclidean_fromVec (rootState σ)) ((normalized_iff_norm_toEuclidean_fromVec _).mp hx.1)
    ((normalized_iff_norm_toEuclidean_fromVec _).mp hy.1)
    ((normalized_iff_norm_toEuclidean_fromVec _).mp hmid.1)
  rw [norm_inner_symm (toEuclidean_fromVec x),norm_inner_symm (toEuclidean_fromVec y)] at h
  simp only [inner_euclidean_fromVec,hxs,hys] at h
  rw [(g1 D ρ σ hρ hσ).2.2.1]
  exact h.trans (by linarith [purification_overlap_le_froot le_rfl hx hy])

end Qatlib.Concepts.MixedFidelity.FidelityMetric
