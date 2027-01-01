/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDoublet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two independent orthogonality constraints in a three-dimensional trial space

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

private theorem solve_last (x y z a b c : ℝ) (hz : z ≠ 0) :
    ∃ u v w : ℝ, 0 < u^2+v^2+w^2 ∧ u*x+v*y+w*z = 0 ∧ u*a+v*b+w*c = 0 := by
  obtain ⟨u,v,hm,ht⟩ := plane (z*a-c*x) (z*b-c*y)
  refine ⟨u,v,-(u*x+v*y)/z,?_,?_,?_⟩
  · rw [hm.1]
    positivity
  · rw [div_mul_cancel₀ _ hz,add_neg_cancel]
  apply mul_left_cancel₀ hz
  rw [mul_zero,mul_add,← mul_assoc z (_ / z) c,mul_div_cancel₀ _ hz]
  linarith only [ht]

/-- Two evaluations admit a nonzero common kernel on three formal generators. -/
theorem triple (x y z a b c : ℝ) :
    ∃ u v w : ℝ, 0 < u^2+v^2+w^2 ∧ u*x+v*y+w*z = 0 ∧ u*a+v*b+w*c = 0 := by
  by_cases hz : z = 0
  · by_cases hc : c = 0
    · exact ⟨0,0,1,by norm_num,by simp [hz],by simp [hc]⟩
    obtain ⟨u,v,w,h,ha,hb⟩ := solve_last a b c x y z hc
    exact ⟨u,v,w,h,hb,ha⟩
  exact solve_last x y z a b c hz

variable (P : Doublet n a)

/-- Exact mass of an arbitrary addition of the two low components. -/
theorem Doublet.three_mass (hf : ∀ q, dot n (P.vec q) f = 0) (x y z : ℝ) :
    mass₁ n (x • P.vec false+y • P.vec true+z • f) = x^2+y^2+z^2*mass₁ n f := by
  have hf' (q : Bool) := (exchange n f (P.vec q)).trans (hf q)
  have hh : dot n (P.vec true) (P.vec false) = 0 := P.flip true
  rw [← dot_self]
  simp only [add_dot,dot_add,scale_dot,dot_scale]
  simp only [dot_self,hf,hf',P.unit,hh,P.orth]
  ring

/-- Exact energy of the same addition, using the complete weak equations. -/
theorem Doublet.three_energy (hf : ∀ q, dot n (P.vec q) f = 0) (x y z : ℝ) :
    bench n a (x • P.vec false+y • P.vec true+z • f) =
      x^2*P.val false+y^2*P.val true+z^2*bench n a f := by
  have hc (q : Bool) : mix n a f (P.vec q) = 0 := by rw [mix_comm,P.eval,hf,mul_zero]
  have hh : dot n (P.vec true) (P.vec false) = 0 := P.flip true
  rw [← mix_self]
  simp only [add_mix,mix_add,scale_mix,mix_scale]
  simp only [P.eval,hc,dot_self,hf,P.unit,hh,P.orth,mix_self]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
