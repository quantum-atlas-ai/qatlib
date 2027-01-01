/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorObjective.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An optimizer for the computed objective is adequate on the physical one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorObjective

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {M K ρ σ X Y : Matrix I I ℂ} {U : Matrix.unitaryGroup I ℂ} {δ : ℝ} {l : ℕ}

theorem stability (X Y : Matrix I I ℂ) (U : Matrix.unitaryGroup I ℂ) :
    |(U.val*X).trace.re - (U.val*Y).trace.re| ≤ (X-Y).traceNorm := by
  rw [←Complex.sub_re,←Matrix.trace_sub,←Matrix.mul_sub]
  refine (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans ?_)
  have he := Matrix.traceNorm_mul_le_opNorm_traceNorm U.val (X-Y)
  rwa [CStarRing.norm_of_mem_unitary U.property,one_mul] at he

/-- Five additional dyadic digits cover the two truncations, errors
in the cross matrix, and the finite optimization. -/
theorem transfer (hx : X.traceNorm ≤ 2)
    (hy : (Y-X).traceNorm ≤ 7*(1/2^(l+5)))
    (hu : Y.traceNorm ≤ 4 → Near Y U (1/2^(l+5))) :
    Near X U (1/2^(l+1)) := by
  have hh : (1:ℝ)/2^(l+5) ≤ 1/32 := by
    have hc : (1:ℝ) ≤ 2^l := one_le_pow₀ one_le_two
    rw [pow_add,div_le_iff₀ (by positivity)]
    linarith only [hc]
  have hv : Y.traceNorm ≤ 4 := by
    have he := Matrix.traceNorm_add_le (Y-X) X
    rw [sub_add_cancel] at he
    linarith only [he,hy,hx,hh]
  intro V
  have ha := (abs_le.mp (stability Y X V)).1
  have hb := (abs_le.mp (stability Y X U)).2
  have hc : (1:ℝ) / 2^(l+1) = 16 * (1 / 2^(l+5)) := by
    rw [show l+5 = l+1+4 by omega,pow_add (n:=4),←div_div]
    ring
  rw [hc]
  linarith only [ha,hb,hy,hu hv V,show 0 ≤ (1:ℝ)/2^(l+5) by positivity]

end Qatlib.Papers.QImagTime19.MainResults.TaylorObjective
