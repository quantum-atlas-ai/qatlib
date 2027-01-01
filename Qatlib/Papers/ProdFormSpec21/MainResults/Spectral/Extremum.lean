/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Density
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extremal vectors for the exact mixed-state projection formula
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}


/-- A Hermitian matrix on a nonempty finite index has a
nonzero eigenvector at an eigenvalue of extremal magnitude. -/
theorem extremal [Nonempty ι] (ha : A.IsHermitian) :
    ∃ (v : QState ι) (a : ℝ), v ≠ 0 ∧ |a| = ‖A‖ ∧ A *ᵥ v = (a:ℂ) • v := by
  have he : ∃ a ∈ spectrum ℝ A, |a| = ‖A‖ := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A
        (show IsSelfAdjoint A from ha) with h|h
    · exact ⟨_,h,abs_of_nonneg (norm_nonneg _)⟩
    exact ⟨_,h,by rw [abs_neg,abs_of_nonneg (norm_nonneg _)]⟩
  obtain ⟨a,h,he⟩ := he
  rw [ha.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i,rfl⟩ := h
  refine ⟨⇑(ha.eigenvectorBasis i),_,?_,he,?_⟩
  · intro hv
    have hz : ha.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hv
    have hn := ha.eigenvectorBasis.orthonormal.1 i
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  simpa only [RCLike.real_smul_eq_coe_smul] using! ha.mulVec_eigenvectorBasis i

/-- The square of the projection difference commutes with each
of its two projectors. No dimension information is needed. -/
theorem square_commutes (hp : Projector P) (hq : Projector Q) :
    ((P-Q)*(P-Q))*P = P*((P-Q)*(P-Q)) := by
  have he : (P-Q)*(P-Q) = P-P*Q-Q*P+Q := by
    rw [sub_mul,mul_sub,mul_sub,hp.2,hq.2]
    abel
  rw [he,add_mul,mul_add,sub_mul,mul_sub,sub_mul,mul_sub,hp.2,
    Matrix.mul_assoc Q P P,hp.2,← Matrix.mul_assoc P P Q,hp.2,Matrix.mul_assoc P Q P]
  abel

omit [DecidableEq ι] in
/-- With distance below one, a nonzero eigenvector of
P−Q at a nonzero eigenvalue has a nonzero P component. -/
theorem project_ne {v : QState ι} (hq : Projector Q) (hv : v ≠ 0)
    (hx : (P-Q) *ᵥ v = (x:ℂ) • v) (ha : 0 < |x|) (hb : |x| < 1) : P *ᵥ v ≠ 0 := by
  intro he
  rw [sub_mulVec,he,zero_sub] at hx
  have hh : Q *ᵥ v = -(x:ℂ) • v := by simpa only [neg_smul,neg_neg] using congrArg Neg.neg hx
  have hz := congrArg (fun z => Q *ᵥ z) hh
  rw [mulVec_mulVec,hq.2,mulVec_smul,hh,← mul_smul] at hz
  have hs : (-(x:ℂ) - -(x:ℂ)* -(x:ℂ)) • v = 0 := by rw [sub_smul,hz,sub_self]
  have h₁ := (smul_eq_zero.mp hs).resolve_right hv
  have h₂ : (-(x:ℂ)) * (1+(x:ℂ)) = 0 := by
    rw [← h₁]
    ring
  have hx' : x ≠ 0 := abs_pos.mp ha
  have h₃ := (mul_eq_zero.mp h₂).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx'))
  have h₄ := congrArg Complex.re h₃
  rw [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at h₄
  linarith [(abs_lt.mp hb).1]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
