/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Scale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First moment of the search time in a window conditioned on a miss
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Real (sin cos)
variable {x y a r : ℝ}
variable {p : Parameters}
open Finset

/-- Rejection probability for one chosen number of iterations. -/
def reject (p : Parameters) (j : ℕ) := (1+cos ((2*(j:ℝ)+1)*p.angle))/2

/-- Rejected mass before dividing by the uniform sample size. -/
def mass (p : Parameters) (m : ℕ) := ∑ j ∈ range m, reject p j

/-- Iterations weighted by the probability of rejection. -/
def moment (p : Parameters) (m : ℕ) := ∑ j ∈ range m, (j:ℝ)*reject p j

theorem reject_nonneg (p : Parameters) (j : ℕ) : 0 ≤ reject p j := by
  unfold reject
  linarith only [Real.neg_one_le_cos ((2*(j:ℝ)+1)*p.angle)]

theorem mass_pos (p : Parameters) {m : ℕ} (hm : 0 < m) : 0 < mass p m := by
  apply sum_pos' (fun j _ => reject_nonneg p j)
  refine ⟨0,mem_range.mpr hm,?_⟩
  have ht := Real.cos_pos_of_mem_Ioo (x := p.angle/2) (by
    constructor <;> linarith [p.upper,p.pos,Real.pi_pos])
  simp only [reject,Nat.cast_zero,mul_zero,zero_add,one_mul]
  have he := Real.cos_two_mul (p.angle/2)
  rw [show 2*(p.angle/2) = p.angle by ring] at he
  nlinarith only [he,sq_pos_of_pos ht]

private theorem shift (b u : ℝ) :
    sin (u+b)*cos (u+b) - sin u*cos u = sin b*cos (2*u+b) ∧
    sin (u+b)*cos (u+b) + sin u*cos u = cos b*sin (2*u+b) ∧
    sin (u+b)^2 - sin u^2 = sin b*sin (2*u+b) := by
  have h₁ := Real.sin_add (2*u+b) b
  have h₂ := Real.sin_sub (2*u+b) b
  have h₃ := Real.cos_add (2*u+b) b
  have h₄ := Real.cos_sub (2*u+b) b
  rw [show 2*u+b+b = 2*(u+b) by ring,Real.sin_two_mul] at h₁
  rw [add_sub_cancel_right,Real.sin_two_mul] at h₂
  rw [show 2*u+b+b = 2*(u+b) by ring,Real.cos_two_mul_eq_one_sub] at h₃
  rw [add_sub_cancel_right,Real.cos_two_mul_eq_one_sub] at h₄
  exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂],by linarith only [h₃,h₄]⟩

/-- Telescoping both moments retains the dependence of the failed
iteration count on the measured outcome. -/
theorem identities (p : Parameters) (m : ℕ) :
    let s := scale p
    let u := (m:ℝ)*p.angle
    2*s*mass p m = m*s+sin u*cos u ∧
      2*s^2*(((m:ℝ)-1)*mass p m - 2*moment p m) =
        cos p.angle*sin u^2 - m*s*sin u*cos u := by
  dsimp only [scale]
  induction m with
  | zero => simp [mass,moment]
  | succ m ih =>
    have hm : mass p (m+1) = mass p m + reject p m := by rw [mass,sum_range_succ,mass]
    have hw : moment p (m+1) = moment p m + (m:ℝ)*reject p m := by
      rw [moment,sum_range_succ,moment]
    obtain ⟨ha,hb,hc⟩ := shift p.angle ((m:ℝ)*p.angle)
    rw [hm,hw,reject,Nat.cast_succ,
      show ((m:ℝ)+1)*p.angle = (m:ℝ)*p.angle+p.angle by ring,
      show (2*(m:ℝ)+1)*p.angle = 2*((m:ℝ)*p.angle)+p.angle by ring]
    constructor
    · linarith only [ih.1,ha]
    · linarith only [ih.2,congrArg (fun z : ℝ => sin p.angle*z) ih.1,
        congrArg (fun z : ℝ => (m:ℝ)*sin p.angle*z) ha,
        congrArg (fun z : ℝ => sin p.angle*z) hb,
        congrArg (fun z : ℝ => cos p.angle*z) hc]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
