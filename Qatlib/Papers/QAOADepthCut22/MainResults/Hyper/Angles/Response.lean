/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Damping
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact limiting response at depth one in Eq. (8.10)

For a fixed interaction size q=k+1 the only two nonzero cost phases
multiply conjugate powers. The formula below uses the signs of the two
outer path positions and the paper's normalization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Message.OneLayer
open scoped ComplexConjugate

/-- Reversed central trace, corresponding to the negative position. -/
theorem backward (β : ℝ) (u : Ends) :
    ∑ z, f (angle β) (path u z) * zz z u.2 =
      if u.1 = u.2 then (Real.cos (2*β) : ℂ)/2 else
        Complex.I * (Real.sin (2*β) : ℂ)/2 := by
  rcases u with ⟨_|_,_|_⟩ <;>
    simp only [Fintype.sum_bool,path_weight,q,zz,sgn,Real.sin_neg,Real.cos_neg,
      Real.cos_two_mul',Real.sin_two_mul,Complex.ofReal_neg] <;>
    norm_num [-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Complex number in the response at one of the two outer positions. -/
def phasor (β γ : ℝ) : ℂ :=
  (Real.cos (2*β) : ℂ) + Complex.I * (Real.sin (2*β) : ℂ) * (decay γ : ℂ)

/-- The correlation at the positive position is the conjugate response. -/
theorem forward (k : ℕ) (β γ : ℝ) :
    correlation k (angle β) (angle γ) 1 (middle 1) (left 0) = conj (phasor β γ) := by
  rw [correlation,Hyper.moment,sum_paths]
  change (∑ u : Ends, ∑ z, f (angle β) (path u z) *
    Complex.exp (exponent k (angle γ) (correlation k (angle β) (angle γ) 0) (path u z)) *
    zz z u.1) = _
  simp only [damping_eq,mul_right_comm (f _ _)
    (if _ then (1:ℂ) else (decay γ : ℂ)),← Finset.sum_mul,signed_trace]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [phasor,-Complex.ofReal_sin,-Complex.ofReal_cos]
  ring

/-- The negative outer position has the unreversed response. -/
theorem reverse (k : ℕ) (β γ : ℝ) :
    correlation k (angle β) (angle γ) 1 (middle 1) (right 0) = phasor β γ := by
  rw [correlation,Hyper.moment,sum_paths]
  change (∑ u : Ends, ∑ z, f (angle β) (path u z) *
    Complex.exp (exponent k (angle γ) (correlation k (angle β) (angle γ) 0) (path u z)) *
    zz z u.2) = _
  simp only [damping_eq,mul_right_comm (f _ _)
    (if _ then (1:ℂ) else (decay γ : ℂ)),← Finset.sum_mul,backward]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [phasor]
  ring

/-- Limiting coefficient of the actual q-ary recursion at one layer. -/
theorem response (k : ℕ) (β γ : ℝ) :
    (infiniteValue k (angle β) (angle γ)).re =
      2 * γ * (phasor β γ ^ (k+1)).im / Real.sqrt (2 * ((k:ℝ)+1)) := by
  rw [infiniteValue,triple,(angles _ _).1,(angles _ _).2,center_angle,
    Complex.ofReal_zero,zero_mul,zero_add,forward,reverse,← map_pow]
  let r := Real.sqrt (2 * ((k:ℝ)+1))
  let z := phasor β γ ^ (k+1)
  change (Complex.I / (r:ℂ) * ((γ:ℂ) * conj z + ((-γ:ℝ):ℂ) * z)).re = 2 * γ * z.im / r
  rw [div_mul_eq_mul_div]
  simp [Complex.div_ofReal_re]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
