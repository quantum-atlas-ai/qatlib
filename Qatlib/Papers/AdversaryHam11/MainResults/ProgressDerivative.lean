/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryHam11.MainResults.HamiltonianOracleModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Differentiating the complex adversary progress

In [YongeMallo2011], §3, the common driver cancels when comparing input-dependent
Schrödinger trajectories. Differentiating the complex overlap before taking its modulus
gives an identity even at a zero overlap and accommodates signed weights in the finite sum.
-/

public section

set_option autoImplicit false

open Qatlib.Papers.AdversaryHam11.MainResults Qatlib.Foundations.PureStateMath
open Matrix

namespace Qatlib.Papers.AdversaryHam11.MainResults

variable {X H : Type} [Fintype X] [Fintype H] [DecidableEq H] {n : ℕ}

/-- The overlap derivative involves only the oracle difference. Self-adjointness of the
left Hamiltonian permits moving it across the complex inner product. -/
theorem pair_overlap_derivative (M : HamiltonianModel X H n) (x y : X) (t : ℝ)
    (hH : (M.totalHam x t).IsHermitian) :
    HasDerivAt (fun u => Inner (M.state x u) (M.state y u))
      (Complex.I * Inner (M.state x t) (((M.coupling t : ℂ) •
        ((∑ j, M.oracle x j) - ∑ j, M.oracle y j)).mulVec (M.state y t))) t := by
  let du := (-Complex.I) • (M.totalHam x t).mulVec (M.state x t)
  let dv := (-Complex.I) • (M.totalHam y t).mulVec (M.state y t)
  have hder : HasDerivAt (fun u => Inner (M.state x u) (M.state y u))
      (Inner du (M.state y t) + Inner (M.state x t) dv) t := by
    simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    exact ((hasDerivAt_pi.mp (M.schrodinger x t) i).star).mul
      (hasDerivAt_pi.mp (M.schrodinger y t) i)
  have hdiff : M.totalHam x t - M.totalHam y t =
      (M.coupling t : ℂ) • ((∑ j, M.oracle x j) - ∑ j, M.oracle y j) := by
    rw [M.totalHam_eq, M.totalHam_eq, smul_sub]
    abel
  rw [← hdiff, Matrix.sub_mulVec]
  convert hder using 1
  dsimp only [du, dv]
  have hmove := inner_mulVec_left_rect (M.totalHam x t) (M.state x t) (M.state y t)
  rw [hH.eq] at hmove
  simp only [Qatlib.Foundations.PureStateMath.Inner, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_sub,
    smul_eq_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at hmove ⊢
  rw [hmove]
  ring

/-- The full finite weighted progress has a derivative obtained by summing oracle
differences. There is no input-independent driver term or division by an overlap. -/
theorem progress_hasDerivAt (M : HamiltonianModel X H n) (Γ : Matrix X X ℝ) (δ : X → ℝ)
    (t : ℝ) (hH : ∀ x, (M.totalHam x t).IsHermitian) :
    HasDerivAt (progressMeasure Γ δ M.state)
      (∑ x, ∑ y, (Γ x y : ℂ) * (δ x : ℂ) * (δ y : ℂ) * (Complex.I *
        Inner (M.state x t) (((M.coupling t : ℂ) •
          ((∑ j, M.oracle x j) - ∑ j, M.oracle y j)).mulVec (M.state y t)))) t := by
  unfold progressMeasure
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
    (pair_overlap_derivative M x y t (hH x)).const_mul _

end Qatlib.Papers.AdversaryHam11.MainResults
