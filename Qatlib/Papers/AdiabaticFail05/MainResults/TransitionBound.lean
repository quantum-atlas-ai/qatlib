/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.CorrectedAmplitude
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-level transition probabilities from actual evolutions

Appendix A of [FarhiGoldstoneGutmannNagaj2008] compares the final
excited-state amplitude with `1/T`. A bound on the maximum squared
corrected amplitude avoids division by the evolving amplitude at
its zeros. The path-dependent constant works for all positive runtimes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath

open Matrix Filter Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Topology ContDiff
open scoped Asymptotics Matrix.Norms.L2Operator

private theorem scalar_growth {g : ℝ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hc : ContinuousOn g (Set.Icc 0 1))
    (hd : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∃ a r : ℂ, a.re = 0 ∧ ‖r‖ ≤ B ∧
      HasDerivAt g (a * g s + r) s) : ‖g 1‖ ≤ ‖g 0‖ + 2*B := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.norm
  let M := ‖g t‖
  have hu (s : ℝ) (hs : s ∈ interior (Set.Icc (0:ℝ) 1)) :
      DifferentiableAt ℝ (fun u => ‖g u‖^2) s ∧
        deriv (fun u => ‖g u‖^2) s ≤ 2 * B * M := by
    obtain ⟨a, r, ha, hr, hg⟩ := hd s (by simpa only [interior_Icc] using hs)
    refine ⟨hg.norm_sq.differentiableAt, hg.norm_sq.deriv.le.trans ?_⟩
    have h₁ : ‖g s‖ ≤ M := hmax (interior_subset hs)
    have h₂ := mul_le_mul hr h₁ (norm_nonneg _) hb
    have h₃ := Complex.re_le_norm (r * (starRingEnd ℂ) (g s))
    rw [norm_mul, Complex.norm_conj] at h₃
    have hz : (a * g s * (starRingEnd ℂ) (g s)).re = 0 := by
      rw [mul_assoc, Complex.mul_conj, Complex.mul_re, ha]
      simp
    rw [Complex.inner, add_mul, Complex.add_re, hz]
    linarith only [h₂, h₃]
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 1) (hc.norm.pow 2)
    (fun s hs => (hu s hs).1.differentiableWithinAt)
    (fun s hs => (hu s hs).2) 0 (Set.left_mem_Icc.mpr zero_le_one) t ht ht.1
  have hm : 0 ≤ M := norm_nonneg _
  have hq : M^2 - ‖g 0‖^2 ≤ 2*B*M := by
    rw [sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  apply le_trans (show ‖g 1‖ ≤ M from hmax (Set.right_mem_Icc.mpr zero_le_one))
  by_contra! hbad
  have hp : 0 < M := lt_of_le_of_lt (by positivity) hbad
  have h₁ : ‖g 0‖ ≤ M := hmax (Set.left_mem_Icc.mpr zero_le_one)
  linarith only [mul_lt_mul_of_pos_right hbad hp, hq,
    mul_le_mul_of_nonneg_left h₁ (norm_nonneg (g 0))]

variable (P : TwoLevelPath)

/-- One constant, depending only on the fixed Hamiltonian and the smooth
eigenframe, bounds the excited amplitude and the transition probability for
every actual run from the lower eigenstate. -/
theorem transition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ ψ : ℝ → QState Bool,
      Evolves (P.scaled T) ψ 1 → ψ 0 = P.ground 0 →
      let z := QInner (P.excited 1) (ψ 1)
      ‖z‖ ≤ C/T ∧ ‖z‖^2 ≤ C^2/T^2 := by
  obtain ⟨B, hb, hB⟩ := P.bounded
  let C := ‖P.coupling 0‖ + 2*B + ‖P.coupling 1‖
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro T hT ψ hψ hinit z
  have hg : ‖P.corrected T ψ 1‖ ≤ ‖P.corrected T ψ 0‖ + 2*B := by
    apply scalar_growth hb (P.corrected_continuous hψ)
    intro s hs
    have hc := Set.Ioo_subset_Icc_self hs
    refine ⟨_, _, ?_, (P.forcing_le hc (P.normalized hψ hinit hc)).trans (hB s hc),
      P.corrected_derivative hψ hs⟩
    simp [Complex.mul_re, Complex.mul_im, P.phaseRate_re hs]
  have hz := Set.left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have ho := Set.right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have h₀ : P.corrected T ψ 0 = P.coupling 0 := by
    rw [corrected, hinit, P.orthogonal 0 hz, show QInner (P.ground 0) (P.ground 0) = 1 from
      inner_self_eq_one (P.ground_norm 0 hz)]
    ring
  have h₁ : ‖QInner (P.ground 1) (ψ 1)‖ ≤ 1 := by
    have h := inner_norm_le (P.ground 1) (ψ 1)
    rwa [show nrmSq (P.ground 1) = 1 from P.ground_norm 1 ho, show nrmSq (ψ 1) = 1 from
      P.normalized hψ hinit ho, Real.sqrt_one, one_mul] at h
  rw [h₀] at hg
  have ha : ‖z‖ ≤ C/T := by
    rw [le_div_iff₀ hT]
    calc
      ‖z‖ * T = ‖Complex.I * T * z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hT, one_mul, mul_comm]
      _ = ‖P.corrected T ψ 1 - P.coupling 1 * QInner (P.ground 1) (ψ 1)‖ := by
        rw [corrected, add_sub_cancel_right]
      _ ≤ C := by
        refine (norm_sub_le _ _).trans (add_le_add hg ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) h₁
  exact ⟨ha, (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (div_pow C T 2)⟩

/-- Appendix A in asymptotic notation. The state family is constrained by
its initial condition and differential equation only. -/
theorem transition_orders {ψ : ℝ → ℝ → QState Bool}
    (hsol : ∀ T > 0, Evolves (P.scaled T) (ψ T) 1 ∧ ψ T 0 = P.ground 0) :
    let z := fun T => QInner (P.excited 1) (ψ T 1)
    (z =O[atTop] fun T => 1/T) ∧ ((fun T => ‖z T‖^2) =O[atTop] fun T => 1/T^2) := by
  intro z
  obtain ⟨C, _, hC⟩ := P.transition_bound
  constructor
  · apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop 0] with T ht
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/T), mul_one_div]
    exact (hC T ht _ (hsol T ht).1 (hsol T ht).2).1
  · apply Asymptotics.IsBigO.of_bound (C^2)
    filter_upwards [eventually_gt_atTop 0] with T ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/T^2),
      mul_one_div]
    exact (hC T ht _ (hsol T ht).1 (hsol T ht).2).2

/-- The concrete ordered propagator initialized in the lower eigenvector. -/
def propagated (T : ℝ) : ℝ → QState Bool :=
  evolve (P.scaled T) (P.ground 0)

/-- Continuous Hamiltonians give concrete solutions of the scaled initial
value problem by the ordered propagator. -/
theorem propagated_solves (hH : Continuous P.ham) (T : ℝ) :
    Evolves (P.scaled T) (P.propagated T) 1 ∧ P.propagated T 0 = P.ground 0 :=
  ⟨evolve_solves (hH.const_smul (T:ℂ)) _ _, evolve_zero _ _⟩

end Qatlib.Papers.AdiabaticFail05.MainResults.TwoLevelPath
