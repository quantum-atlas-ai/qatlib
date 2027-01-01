/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.QubitWork
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RootGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform transition estimate at every intermediate time

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open Qatlib.Foundations.PureStateMath.Reflection

/-- The imaginary diagonal term does not contribute to the growth of the modulus.
The same bound works up to any point in the interval. -/
theorem scalar (hd : 0 ≤ d) (hs : s ∈ Icc (0:ℝ) 1)
    {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, ∃ a r : ℂ, a.re = 0 ∧ ‖r‖ ≤ d ∧
      HasDerivAt g (a * g t + r) t) :
    ‖g s‖ ≤ ‖g 0‖ + d := by
  let q := fun t => ‖g t‖^2
  have hi : Ioo (0:ℝ) s ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hs.2
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) s) :
      HasDerivAt q (deriv q t) t ∧ deriv q t ≤ 2 * Real.sqrt (q t) * d := by
    obtain ⟨a,r,ha,hr,hg⟩ := hv t (hi ht)
    refine ⟨hg.norm_sq.differentiableAt.hasDerivAt,hg.norm_sq.deriv.le.trans ?_⟩
    have h₁ := Complex.re_le_norm (r * (starRingEnd ℂ) (g t))
    rw [norm_mul,Complex.norm_conj] at h₁
    have hz : (a * g t * (starRingEnd ℂ) (g t)).re = 0 := by
      rw [mul_assoc,Complex.mul_conj,Complex.mul_re,ha]
      simp
    rw [Complex.inner,add_mul,Complex.add_re,hz,show q t = ‖g t‖^2 from rfl,
      Real.sqrt_sq (norm_nonneg _)]
    linarith only [h₁,mul_le_mul_of_nonneg_right hr (norm_nonneg (g t))]
  have h := growth (g := q) (u := deriv q) hs.1 hd
    ((hc.norm.pow 2).mono (Icc_subset_Icc le_rfl hs.2))
    (fun _ _ => sq_nonneg _) (fun t ht => (he t ht).1) (fun t ht => (he t ht).2)
  unfold q at h
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),sub_zero] at h
  exact h.trans (add_le_add_right (mul_le_of_le_one_left hd hs.2) _)

/-- An inverse-time amplitude bound, uniform in the observation point.
Both boundary terms of the corrected amplitude are retained. -/
theorem interior (P : TwoLevelPath) :
    ∃ C : ℝ, 0 < C ∧ ∀ T > 0, ∀ ψ : ℝ → QState Bool,
      Evolves (P.scaled T) ψ 1 → ψ 0 = P.ground 0 →
      ∀ s ∈ Icc (0:ℝ) 1, ‖QInner (P.excited s) (ψ s)‖ ≤ C/T := by
  obtain ⟨B,hb,hB⟩ := P.bounded
  have hc : ContinuousOn (fun t => ‖P.coupling t‖) (Icc (0:ℝ) 1) :=
    fun t ht => (P.coupling_smooth ht).continuousAt.norm.continuousWithinAt
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  refine ⟨‖P.coupling 0‖ + B + ‖P.coupling x‖ + 1,by positivity,?_⟩
  intro T hT ψ hp h0 s hs
  have hg : ‖P.corrected T ψ s‖ ≤ ‖P.corrected T ψ 0‖ + B := by
    apply scalar hb hs (P.corrected_continuous hp)
    intro t ht
    have hi := Ioo_subset_Icc_self ht
    refine ⟨_,_,?_,(P.forcing_le hi (P.normalized hp h0 hi)).trans (hB t hi),
      P.corrected_derivative hp ht⟩
    simp [Complex.mul_re,Complex.mul_im,P.phaseRate_re ht]
  have hz := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hi : P.corrected T ψ 0 = P.coupling 0 := by
    rw [TwoLevelPath.corrected,h0,P.orthogonal 0 hz,
      show QInner (P.ground 0) (P.ground 0) = 1 from inner_self_eq_one (P.ground_norm 0 hz)]
    ring
  rw [hi] at hg
  have he : ‖QInner (P.ground s) (ψ s)‖ ≤ 1 := by
    have h := inner_norm_le (P.ground s) (ψ s)
    rwa [show nrmSq (P.ground s) = 1 from P.ground_norm s hs,
      show nrmSq (ψ s) = 1 from P.normalized hp h0 hs,Real.sqrt_one,one_mul] at h
  rw [le_div_iff₀ hT]
  have hq : ‖QInner (P.excited s) (ψ s)‖ * T =
      ‖P.corrected T ψ s - P.coupling s * QInner (P.ground s) (ψ s)‖ := by
    rw [TwoLevelPath.corrected,add_sub_cancel_right,norm_mul,norm_mul,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,one_mul,mul_comm]
  rw [hq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hb' : ‖P.coupling s‖ ≤ ‖P.coupling x‖ := hx hs
  linarith [mul_le_of_le_one_right (norm_nonneg (P.coupling s)) he]

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
