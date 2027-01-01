/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Complement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First differences of spectral projectors and complementary resolvents
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}


/-- Chaining two explicit operator-norm upper bounds. -/
theorem mul_bound (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ y) : ‖A*B‖ ≤ x*y :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The change of the tracked projection factors through
the change of the shifted unitary on the two complements. -/
theorem projector_change (ha : Complement A P R g) (hb : Complement B Q S g) :
    P-Q = P*(B-A)*S + R*(B-A)*Q := by
  obtain ⟨_,_,_,_,hpa,_,_,hra,_⟩ := ha
  obtain ⟨_,_,_,hbq,_,_,_,_,hbs⟩ := hb
  rw [mul_sub,hpa,sub_zero,Matrix.mul_assoc,hbs,mul_sub R B A,sub_mul,hra,
    Matrix.mul_assoc R B,hbq,mul_zero,sub_mul,one_mul]
  simp only [mul_sub,mul_one]
  abel

/-- The reduced resolvent change includes the motion of
the tracked projector as well as the resolvent identity. -/
theorem resolvent_change (ha : Complement A P R g) (hb : Complement B Q S g) :
    R-S = R*(B-A)*S + R*(Q-P) + (Q-P)*S := by
  obtain ⟨_,_,_,_,_,hrp,_,hra,_⟩ := ha
  obtain ⟨_,_,_,_,_,_,hqs,_,hbs⟩ := hb
  rw [mul_sub,sub_mul,Matrix.mul_assoc R B,hbs,hra,mul_sub,mul_one,sub_mul,one_mul,
    mul_sub,hrp,sub_mul,hqs]
  abel

/-- Two neighboring samples whose shifted operators differ
by at most twice the gap times α have projection difference
at most 4α. -/
theorem projection_step (ha : Complement A P R g) (hb : Complement B Q S g)
    (hg : 0 < g) (hd : ‖A-B‖ ≤ 2*g*α) : ‖P-Q‖ ≤ 4*α := by
  have h := projector_change ha hb
  obtain ⟨_,hp,hr,_⟩ := ha
  obtain ⟨_,hq,hs,_⟩ := hb
  rw [h]
  rw [norm_sub_rev] at hd
  exact (norm_add_le _ _).trans ((add_le_add (mul_bound (mul_bound hp hd) hs)
    (mul_bound (mul_bound hr hd) hq)).trans_eq (by field_simp;ring))

/-- The change in the inverse on the complementary
subspace costs one additional inverse power of the gap. -/
theorem resolvent_step (ha : Complement A P R g) (hb : Complement B Q S g)
    (hg : 0 < g) (hd : ‖A-B‖ ≤ 2*g*α) : ‖R-S‖ ≤ 10*α/g := by
  have hp := projection_step ha hb hg hd
  have h := resolvent_change ha hb
  obtain ⟨_,_,hr,_⟩ := ha
  obtain ⟨_,_,hs,_⟩ := hb
  rw [h]
  rw [norm_sub_rev] at hd hp
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (mul_bound (mul_bound hr hd) hs) (mul_bound hr hp)))
      (mul_bound hp hs)).trans_eq ?_)
  field_simp
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
