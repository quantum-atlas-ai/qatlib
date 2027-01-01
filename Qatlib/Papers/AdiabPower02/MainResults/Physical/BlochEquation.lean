/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deriving the Bloch equation from the complex register dynamics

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


namespace Bloch

open Motion

/-- False-bit velocity in addition to the true-bit velocity. -/
theorem speed_zero (T s : ℝ) (v : QState Bool) :
    speed T s v false = -Complex.I * T * ((1-(s:ℂ))*(v false-v true)/2) := by
  rw [← sub_add_cancel (speed T s v false) (speed T s v true),
    speed_difference,speed_true]
  ring

/-- The time-ordered propagator is an exact solution of the real equation. -/
theorem equation (T : ℝ) : Flows (physical T) T := by
  refine ⟨regular T,?_⟩
  intro s hs
  have hd : HasDerivAt (bit T) (speed T s (bit T s)) s :=
    (solves T).1.equation s hs
  have hf := hasDerivAt_pi.mp hd false
  have ht := hasDerivAt_pi.mp hd true
  have hfr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hfi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have htr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ht
  have hti := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ht
  refine ⟨(((hfr.mul htr).add (hfi.mul hti)).const_mul 2).congr_deriv ?_,
    (((hfr.mul hti).sub (hfi.mul htr)).const_mul 2).congr_deriv ?_,
    (hf.norm_sq.sub ht.norm_sq).congr_deriv ?_⟩
  · simp [physical,Y,speed_zero,speed_true,Complex.mul_re,Complex.mul_im]
    ring
  · simp [physical,X,Z,speed_zero,speed_true,Complex.mul_re,Complex.mul_im,
      Complex.sq_norm,Complex.normSq_apply]
    ring
  · rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
    simp [physical,Y,speed_zero,speed_true,RCLike.inner_apply,Complex.mul_re,Complex.mul_im]
    ring

/-- Time reversal exchanges X and Z while retaining the second quadrature. -/
def reflected (v : Curve) : Curve :=
  ⟨fun s => v.z (1-s),fun s => v.y (1-s),fun s => v.x (1-s)⟩

/-- Reversal is an exact symmetry on the given normalized time interval. -/
theorem reflection {v : Curve} (h : Flows v T) : Flows (reflected v) T := by
  have hi : MapsTo (fun t : ℝ => 1-t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hc : ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1) :=
    continuousOn_const.sub continuousOn_id
  refine ⟨⟨h.1.2.2.comp hc hi,h.1.2.1.comp hc hi,h.1.1.comp hc hi⟩,?_⟩
  intro t ht
  obtain ⟨hx,hy,hz⟩ := h.2 (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hd := (hasDerivAt_id' t).const_sub (1:ℝ)
  exact ⟨(hz.comp t hd).congr_deriv (by simp [reflected]),
    (hy.comp t hd).congr_deriv (by simp [reflected]; ring),
    (hx.comp t hd).congr_deriv (by simp [reflected])⟩

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
