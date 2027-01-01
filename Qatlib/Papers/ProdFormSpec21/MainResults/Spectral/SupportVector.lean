/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Extremum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An attaining unit vector in the prescribed range
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
variable {v w : QState ι} {a b : ℂ}

omit [DecidableEq ι] in
/-- Positive Euclidean norm of a nonzero state. -/
theorem vector_pos (hv : v ≠ 0) : 0 < ‖toEuclidean_fromVec v‖ := by
  refine norm_pos_iff.mpr (fun h => hv ?_)
  exact congrArg toVec_fromEuclidean h

omit [DecidableEq ι] in
/-- Normalize an arbitrary nonzero vector while preserving
its common eigenspace for two specified operators. -/
theorem normalize_pair (hv : v ≠ 0) (ha : A *ᵥ v = a • v) (hb : B *ᵥ v = b • v) :
    ∃ w : QState ι, Normalized w ∧ A *ᵥ w = a • w ∧ B *ᵥ w = b • w := by
  let c := (‖toEuclidean_fromVec v‖:ℂ)⁻¹
  refine ⟨c • v,?_,?_,?_⟩
  · apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
    change ‖c • toEuclidean_fromVec v‖ = 1
    rw [norm_smul,show ‖c‖ = ‖toEuclidean_fromVec v‖⁻¹ by
      rw [show c = (‖toEuclidean_fromVec v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (vector_pos hv).le],inv_mul_cancel₀ (vector_pos hv).ne']
  · rw [mulVec_smul,ha,smul_comm c]
  rw [mulVec_smul,hb,smul_comm c]

/-- A supported unit vector attains the largest possible
eigenvalue of the squared difference. This argument uses
no assumption about a shared codimension-one subspace. -/
theorem peak_vector [Nonempty ι] (hp : Projector P) (hq : Projector Q)
    (hd : ‖P-Q‖ < 1) (hn : P ≠ Q) :
    ∃ w : QState ι, Normalized w ∧ P *ᵥ w = w ∧
      ((P-Q)*(P-Q)) *ᵥ w = ((‖P-Q‖^2:ℝ):ℂ) • w := by
  obtain ⟨v,x,hv,hx,he⟩ := extremal (hp.1.sub hq.1)
  have ha : 0 < |x| := hx.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have h₁ := project_ne hq hv he ha (hx.trans_lt hd)
  have h₂ : P *ᵥ (P *ᵥ v) = (1:ℂ) • (P *ᵥ v) := by rw [mulVec_mulVec,hp.2,one_smul]
  have h₃ : ((P-Q)*(P-Q)) *ᵥ (P *ᵥ v) = ((‖P-Q‖^2:ℝ):ℂ) • (P *ᵥ v) := by
    rw [mulVec_mulVec,square_commutes hp hq,← mulVec_mulVec,← mulVec_mulVec,he,
      mulVec_smul,he,← mul_smul,mulVec_smul,← hx,sq_abs,Complex.ofReal_pow,pow_two]
  obtain ⟨w,hw,hu,ht⟩ := normalize_pair h₁ h₂ h₃
  exact ⟨w,hw,hu.trans (one_smul _ _),ht⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
