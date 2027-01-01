/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SupportVector
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TraceLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact minimum in Appendix D for finite mixed states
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
/-- The library's function-valued rank-one expression is a
positive density operator on a normalized state. -/
theorem rank_density (hv : Normalized v) : Density (rankOne v) :=
  outerProduct_density hv

omit [DecidableEq ι] in
/-- A pure eigenstate evaluates a matrix at its eigenvalue. -/
theorem rank_trace (hv : Normalized v) (ha : A *ᵥ v = a • v) :
    trace (rankOne v * A) = a := by
  have hh : A * rankOne v = a • rankOne v := by
    change A * vecMulVec v (star v) = a • vecMulVec v (star v)
    rw [mul_vecMulVec,ha,smul_vecMulVec]
  rw [trace_mul_comm,hh,trace_smul,(rank_density hv).2,smul_eq_mul,mul_one]

/-- An attaining mixed-state witness can be chosen pure
when the two projectors differ. -/
theorem pure_minimum [Nonempty ι] (hp : Projector P) (hq : Projector Q)
    (hd : ‖P-Q‖ < 1) (hn : P ≠ Q) :
    ∃ v : QState ι, Normalized v ∧ P *ᵥ v = v ∧
      trace (rankOne v * P) = 1 ∧
      (trace (rankOne v * Q)).re = 1 - ‖P-Q‖^2 := by
  obtain ⟨v,hv,hp',hh⟩ := peak_vector hp hq hd hn
  have hr : trace (rankOne v * P) = 1 := rank_trace hv (hp'.trans (one_smul _ _).symm)
  have he := loss_eq_square (rank_density hv) hp hq hr
  rw [conjTranspose_sub,hp.1.eq,hq.1.eq,rank_trace hv hh] at he
  have hf := congrArg Complex.re he
  rw [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hf
  exact ⟨v,hv,hp',hr,by linarith only [hf]⟩

/-- All mixed-state expectations for states supported in P. -/
def observations (P Q : Matrix ι ι ℂ) : Set ℝ :=
  {t | ∃ ρ : Matrix ι ι ℂ, Density ρ ∧ trace (ρ*P) = 1 ∧ t = (trace (ρ*Q)).re}

/-- Appendix D, (46). The minimum is attained and equals
one minus squared operator distance. Existence of one
supported state rules out the empty feasible set. -/
theorem minimum (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) (hd : ‖P-Q‖ < 1) :
    IsLeast (observations P Q) (1 - ‖P-Q‖^2) := by
  constructor
  · by_cases he : P = Q
    · subst Q
      exact ⟨ρ,hρ,h,by simp [h]⟩
    have : Nonempty ι := by
      by_contra! hi
      exact he (Subsingleton.elim _ _)
    obtain ⟨v,hv,_,ha,hb⟩ := pure_minimum hp hq hd he
    exact ⟨_,rank_density hv,ha,hb.symm⟩
  rintro t ⟨σ,hσ,hs,rfl⟩
  linarith only [loss_le hσ hp hq hs]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
