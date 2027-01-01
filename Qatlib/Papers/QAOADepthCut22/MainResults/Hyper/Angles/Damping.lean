/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The one-layer damping factor for every arity

At depth one only the two outer positions enter the exponent. Every
entry of the initial moment matrix restricted to those positions is one,
so the power q−1 leaves this part unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Message.OneLayer

/-- Separate the three positions of a depth-one path. -/
theorem triple (h : Pos 1 → ℂ) :
    ∑ i, h i = h (left 0) + (h (middle 1) + h (right 0)) := by
  change ∑ i : Fin 3, h i = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  rfl

/-- The initial correlation matrix is constant on the four outer
position pairs. -/
theorem initial (k : ℕ) (β γ : ℝ) {i j : Pos 1}
    (hi : i = left 0 ∨ i = right 0) (hj : j = left 0 ∨ j = right 0) :
    correlation k (angle β) (angle γ) 0 i j = 1 := by
  have he (u : Ends) (z : Bool) : path u z i = path u false i := by
    rcases hi with rfl|rfl <;> rfl
  have hf (u : Ends) (z : Bool) : path u z j = path u false j := by
    rcases hj with rfl|rfl <;> rfl
  rw [correlation,Hyper.moment,sum_paths]
  simp only [mul_one,he,hf,← Finset.sum_mul,trace_weight]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,path,left,right,sgn]

/-- Real damping of the two unequal outer spins. -/
def decay (γ : ℝ) := Real.exp (-2*γ^2)

/-- Compute the exponent of Eq. (8.21) on the actual three-site path. -/
theorem damping_eq (k : ℕ) (β γ : ℝ) (u : Ends) (z : Bool) :
    Complex.exp (exponent k (angle γ) (correlation k (angle β) (angle γ) 0) (path u z)) =
      if u.1 = u.2 then 1 else (decay γ : ℂ) := by
  have hl : (left (p := 1) 0) = left 0 ∨ (left (p := 1) 0) = right 0 := Or.inl rfl
  have hr : (right (p := 1) 0) = left 0 ∨ (right (p := 1) 0) = right 0 := Or.inr rfl
  have hg₁ : Gamma (angle γ) (left 0) = γ := (angles _ _).1
  have hg₂ : Gamma (angle γ) (right 0) = -γ := (angles _ _).2
  simp only [exponent,triple,hg₁,hg₂,center_angle,Complex.ofReal_zero,mul_zero,zero_mul,
    zero_add,add_zero,initial k β γ hl hl,initial k β γ hl hr,initial k β γ hr hl,
    initial k β γ hr hr,one_pow,one_mul]
  rcases u with ⟨_|_,_|_⟩ <;>
    norm_num [path,left,right,sgn,decay,Complex.ofReal_exp] <;>
    ring_nf

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
