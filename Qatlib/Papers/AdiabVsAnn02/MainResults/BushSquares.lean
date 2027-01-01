/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushMinima
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two global quadratic bounds for the bush potential

Before the split the discriminant constraint is active. Afterwards
the optimal sum and product are determined by the circle. Both lower
bounds are global and characterize equality in Eq. (45).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation

private theorem squares {t r u v a b c : ℝ} (k : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hz : c*(u^2-4*v)=0)
    (he : ∀ P X S, residual r t P X S =
      a * (S-u*X-k*(P-v*X))^2 + b * (P-v*X)^2 + c * (S^2-4*P*X)) :
    Sharp t r u v := by
  intro α θ
  let P := pair α θ
  let X := base α θ
  let S := cross α θ
  let f := S-u*X-k*(P-v*X)
  let g := P-v*X
  have h₁ : 0 ≤ a*f^2 := mul_nonneg ha.le (sq_nonneg _)
  have h₂ : 0 ≤ b*g^2 := mul_nonneg hb.le (sq_nonneg _)
  have h₃ : 0 ≤ c*(S^2-4*P*X) := mul_nonneg hc (feasible α θ)
  rw [he]
  refine ⟨add_nonneg (add_nonneg h₁ h₂) h₃,?_⟩
  constructor
  · intro h
    change a*f^2 + b*g^2 + c*(S^2-4*P*X) = 0 at h
    have h₄ : a*f^2 = 0 := by linarith
    have h₅ : b*g^2 = 0 := by linarith
    have hf := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₄).resolve_left ha.ne')
    have hg := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₅).resolve_left hb.ne')
    change S = u*X ∧ P = v*X
    change P-v*X = 0 at hg
    unfold f at hf
    rw [hg,mul_zero,sub_zero] at hf
    exact ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hg⟩
  · rintro ⟨h,h'⟩
    rw [h,h']
    linear_combination base α θ ^ 2 * hz

/-- Sharp bound when the two cotangents coincide at z. -/
theorem symmetric_sharp {t z : ℝ} (hz : 0 < z)
    (he : z^4 + 2*t*z^3 = 1) (hd : 0 ≤ z^4 + 4*z^2 - 1) :
    Sharp t (z*(z^2+3)/(2*(z^2+1))) (z+z) (z*z) := by
  let a := (1+z^2)/(4*z)
  let b := 1/(2*z^3)
  let c := (z^4+4*z^2-1)/(4*z*(1+z^2))
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 ≤ c := div_nonneg hd (by positivity)
  refine squares (2*z/(1+z^2)) ha hb hc (by ring) ?_
  intro P X S
  have ht : t = (1-z^4)/(2*z^3) := by
    rw [eq_div_iff (by positivity : (2:ℝ)*z^3 ≠ 0)]
    linarith
  rw [ht]
  unfold residual a b c
  field_simp
  ring

/-- Sharp bound for distinct roots of a quadratic with positive
sum u and product v satisfying u²+v²=1 and u=tv. -/
theorem asymmetric_sharp {t u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : u^2+v^2=1) (ht : u=t*v) :
    Sharp t ((1+v)/(2*u)) u v := by
  let a := (1+v)/(2*u)
  let b := 1/(u*v)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine squares (u/(1+v)) ha hb (le_refl (0:ℝ)) (by ring) ?_
  intro P X S
  have ht' : t = u/v := (eq_div_iff hv.ne').mpr ht.symm
  rw [ht',zero_mul,add_zero]
  unfold residual a b
  calc
    _ = (1+v)/(2*u) * (S-u*X-u/(1+v)*(P-v*X))^2 + 1/(u*v)*(P-v*X)^2 +
        (u^2+v^2-1)*((v+2)*P^2-2*v*P*X-v*X^2)/(2*u*v*(1+v)) := by
      field_simp
      ring
    _ = _ := by rw [he,sub_self,zero_mul,zero_div,add_zero]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation
