/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Uncorrected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer to actual states from three approximate trial rays

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay move_weight stay_bound oscillation)

omit [DecidableEq V] in
/-- The ideal trajectory is stable under the simultaneous perturbation
of all three trial vectors. -/
theorem wave_close (hx : ‖x-u‖ ≤ b) (hy : ‖y-v‖ ≤ b) (hz : ‖z-w‖ ≤ b) (a t : ℝ) :
    ‖tripleWave x z y a t - tripleWave u w v a t‖ ≤ 3*b := by
  have he {q : ℂ} (hq : ‖q‖ ≤ 1) {l r : EuclideanSpace ℂ V} (h : ‖l-r‖ ≤ b) :
      ‖q • l - q • r‖ ≤ b := by
    rw [← smul_sub,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans h
  rw [tripleWave,tripleWave,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (he (endpoint_bounds _ _).1 hx) (he (endpoint_bounds _ _).2 hy)))
    (he (middle_bound _ _) hz)).trans_eq ?_)
  ring

/-- Physical dynamics in the shifted frame for the original input. -/
theorem ChainTest.track (h : ChainTest H x z y a η) (hh : H.IsHermitian) (ht : 0 ≤ t)
    (hx : ‖x-u‖ ≤ b) (hy : ‖y-v‖ ≤ b) (hz : ‖z-w‖ ≤ b) :
    ‖walk H t u - tripleWave u w v a t‖ ≤ 4*b + 3*t*η := by
  have he := propagate hh t ((norm_sub_rev _ _).le.trans hx) (h.evolution hh ht)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tripleWave x z y a t) _).trans ?_
  linarith [wave_close hx hy hz a t]

/-- At the peak, with no orthogonality assumption on the approximate
trial vectors, the receiver is reached with a controlled phase. -/
theorem ChainTest.arrive (h : ChainTest (shifted H (-1)) x z y a η) (hh : H.IsHermitian)
    (ht : 0 ≤ t) (hx : ‖x-u‖ ≤ b) (hy : ‖y-v‖ ≤ b) (hz : ‖z-w‖ ≤ b)
    (he : Real.sqrt 2*a*t = Real.pi) :
    ‖walk H t u - (-phase (-1) t) • v‖ ≤ 4*b + 3*t*η := by
  have hu := h.track (shifted_hermitian hh _) ht hx hy hz
  rw [triple_peak _ _ _ he] at hu
  rwa [shift_phase H (-1),neg_smul,← smul_neg,← smul_sub,phase_action]

/-- Observed probability with an additive error, at every time. The
middle state need only have small overlap with the receiver. -/
theorem ChainTest.weight (h : ChainTest (shifted H (-1)) x z y a η) (hh : H.IsHermitian)
    (ht : 0 ≤ t) (hx : ‖x-u‖ ≤ b) (hy : ‖y-v‖ ≤ b) (hz : ‖z-w‖ ≤ b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪v,u⟫_ℂ = 0) (hw : ‖⟪v,w⟫_ℂ‖ ≤ ε) :
    |‖⟪v,walk H t u⟫_ℂ‖^2 - Real.sin (Real.sqrt 2*a*t/2)^4| ≤
      2*(4*b+3*t*η+ε) := by
  let r := ((stay (Real.sqrt 2*a) t - 1)/2)
  let v' := walk (shifted H (-1)) t u
  have he := h.track (shifted_hermitian hh _) ht hx hy hz
  have ht₀ := norm_inner_le_norm (𝕜 := ℂ) v (v'-tripleWave u w v a t)
  rw [hv,one_mul,inner_sub_right] at ht₀
  have hs := ht₀.trans he
  have ht₁ : ‖⟪v,tripleWave u w v a t⟫_ℂ - r‖ ≤ ε := by
    rw [tripleWave,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      inner_smul_right,ho,mul_zero,zero_add,unit_inner hv,mul_one]
    unfold r
    rw [add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (middle_bound _ _)).trans hw
  have hd := (abs_norm_sub_norm_le ⟪v,v'⟫_ℂ r).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ ⟪v,tripleWave u w v a t⟫_ℂ _).trans (add_le_add hs ht₁))
  have hr : ‖r‖ ≤ 1 := (endpoint_bounds _ _).2
  have hl : ‖⟪v,v'⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv,one_mul]
    exact (walk_norm (shifted_hermitian hh _) t u).le.trans hu.le
  have hh' : ‖r‖^2 = Real.sin (Real.sqrt 2*a*t/2)^4 := by
    unfold r
    rw [opposite,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [phase_read _ _ _ _ (-1),← hh',sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (show ‖⟪v,v'⟫_ℂ‖+‖r‖ ≤ 2 by linarith) hd (abs_nonneg _) (by norm_num)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
