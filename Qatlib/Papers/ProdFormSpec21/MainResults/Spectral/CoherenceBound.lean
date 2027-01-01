/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase and fidelity estimates retaining the unmatched spectral mass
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
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- An average of unitary phases is close to any selected
phase up to twice the total weight of the remaining phases. -/
theorem phase_average {w : Fin D → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (u : Fin D → ℝ) (i : Fin D) :
    ‖(∑ j, phase (u j)*(w j:ℂ))-phase (u i)‖ ≤ 2*(1-w i) := by
  let S := Finset.univ.erase i
  have ha : ∑ j ∈ S, w j = 1-w i := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ i),hs]
  have he : ∑ j, phase (u i)*(w j:ℂ) = phase (u i) := by
    rw [← Finset.mul_sum,← Complex.ofReal_sum,hs,Complex.ofReal_one,mul_one]
  have hd : (∑ j, phase (u j)*(w j:ℂ))-phase (u i) =
      ∑ j ∈ S, (phase (u j)-phase (u i))*(w j:ℂ) := by
    conv_lhs => rhs;rw [← he]
    rw [← Finset.sum_sub_distrib,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      sub_self,add_zero]
    simp only [S,sub_mul]
  rw [hd,← ha,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw j)]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq
    (by rw [phase_norm,phase_norm];norm_num)) (hw j)

/-- The interference amplitude differs from the matched
phase by at most twice the unmatched mass. -/
theorem coherence_bound (he : act F v = (E:ℂ) • v) (hg : Energies G e u)
    (hv : ‖v‖ = 1) (t : ℝ) (i : Fin D) :
    ‖coherence F G v t-phase (t*(E-u i))‖ ≤ 2*(1-‖⟪e i,v⟫_ℂ‖^2) := by
  rw [coherence_sum he hg]
  have hh := e.sum_sq_norm_inner_right v
  rw [hv,one_pow] at hh
  exact phase_average (fun j => sq_nonneg _) hh (fun j => t*(E-u j)) i

/-- The fidelity comparison in (8) and an additive repair
of the phase comparison in (9). The second summand controls
the unmatched contribution of Appendix C. -/
theorem spectral_errors (he : act F v = (E:ℂ) • v) (hg : Energies G e u)
    (hv : ‖v‖ = 1) (t : ℝ) (i : Fin D) :
    let p := 1-‖⟪e i,v⟫_ℂ‖^2
    1-‖coherence F G v t‖^2 ≤ 4*p ∧
      |(coherence F G v t).arg| ≤ 4*(|t| * |E-u i|+2*p) := by
  intro p
  have hh := coherence_bound he hg hv t i
  constructor
  · have hl := norm_sub_norm_le (phase (t*(E-u i))) (coherence F G v t)
    rw [phase_norm,norm_sub_rev] at hl
    unfold p
    linarith only [hh,hl,sq_nonneg (1-‖coherence F G v t‖)]
  have hx := phase_lipschitz (t*(E-u i)) 0
  rw [sub_zero,abs_mul,show phase 0 = 1 by simp [phase]] at hx
  refine (argument_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phase (t*(E-u i))) _).trans (add_le_add hh hx)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
