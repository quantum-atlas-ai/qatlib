/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Ket
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Right
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform price second moment at the crossing

The problem observable has norm n, so a constant difference in its mean
does not alone force well-separated measurement laws. The eigenvalue
equation bounds its second moment in the crossing state independently
of n once the positive field margin has been fixed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε : ℝ}

private theorem scalar {w p x : ℝ} (ε : ℝ)
    (h : (1-s)*w+s*(p*x) = E*x) :
    ε^2*s^2*(x^2*p^2) ≤ 2*(ε*E)^2*x^2 + 2*(ε*(1-s))^2*w^2 := by
  have he : ε*s*(x*p) = ε*E*x-ε*(1-s)*w := by
    linarith only [congrArg (fun a => ε*a) h]
  linarith only [congrArg (fun a => a^2) he,sq_nonneg (ε*E*x+ε*(1-s)*w)]

private theorem moment_core {x : Site n → ℝ} (hd : 0 ≤ d) (hu : strength n d ≤ n)
    (hx : ∑ z, (x z)^2 = 1) (he : bushHLam n d s *ᵥ x = E • x) (ε : ℝ) :
    ε^2*s^2*(∑ z, (x z)^2*(price z)^2) ≤
      2*(ε*E)^2 + 2*(ε*(1-s)*(2*n))^2 := by
  have ha (z : Site n) :
      (1-s)*(bushH0Lam n d *ᵥ x) z + s*(price z*x z) = E*x z := by
    have hh := congrFun he z
    simpa only [bushHLam,bushHP,add_mulVec,smul_mulVec,mulVec_diagonal,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,price] using hh
  have h := sum_le_sum (s := univ) fun z _ => scalar ε (ha z)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,hx,mul_one] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (driver_square hd hu hx)
    (by positivity : 0 ≤ 2*(ε*(1-s))^2)).trans_eq (by ring)

/-- At the crossing the second moment of the unscaled problem
observable is bounded by the reciprocal squared margin. -/
theorem moment (hd : 0 ≤ d) (hu : strength n d ≤ n)
    (hs : s ∈ Set.Ico (0:ℝ) 1) (hl : 1/2 ≤ s)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/128))
    (ht : ε*(drive s*n) ≤ 1/64) {x : Site n → ℝ} (hx : Ground (bushHLam n d s) x) :
    ε^2*(∑ z, (x z)^2*(price z)^2) ≤ 1 := by
  let E := mean x (bushHLam n d s)
  have he : bushHLam n d s *ᵥ x = E • x :=
    ground_eigen (bushHLam_isHermitian _ _ _) hx (by rw [hx.1,mul_one])
  have hp : 0 ≤ E := energy_nonneg hd ⟨hs.1,hs.2.le⟩ x
  have h₁ : ε*E ≤ 1/4 := by
    unfold E
    linarith only [mul_le_mul_of_nonneg_left (ground_last hx) hε.1.le,ht,
      mul_le_mul_of_nonneg_left hs.2.le hε.1.le,hε.2]
  have h₂ : ε*(1-s)*(2*n) ≤ 1/4 := by unfold drive at ht; linarith only [ht]
  have h₀ : 0 ≤ ε*(1-s)*(2*n) :=
    mul_nonneg (mul_nonneg hε.1.le (sub_nonneg.mpr hs.2.le)) (by positivity)
  have h₃ := pow_le_pow_left₀ (mul_nonneg hε.1.le hp) h₁ 2
  have h₄ := pow_le_pow_left₀ h₀ h₂ 2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by linarith : 0 < s))
  linarith only [moment_core hd hu hx.1 he ε,h₃,h₄,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
