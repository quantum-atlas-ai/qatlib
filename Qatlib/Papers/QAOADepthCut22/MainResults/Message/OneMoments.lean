/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.OneLayer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The central moments at depth one

The two central spin moments differ by the sign of their imaginary
part. Compute both for the finite-degree table, retaining the full
cosine damping factor.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

namespace OneLayer


/-- Damping of a path with opposite outer spins. -/
def damping (γ : ℝ) (D : ℕ) := (Real.cos (2*γ/Real.sqrt D) : ℂ)^D

/-- Weight of a full three-bit path including its D branches. -/
def mass (β γ : ℝ) (D : ℕ) (a : Bits 1) :=
  f (angle β) a * HD (angle β) (angle γ) D 1 a

theorem signed_trace (β : ℝ) (u : Ends) :
    ∑ z, f (angle β) (path u z) * zz z u.1 =
      if u.1 = u.2 then (Real.cos (2*β) : ℂ)/2 else
        -Complex.I * (Real.sin (2*β) : ℂ)/2 := by
  rcases u with ⟨_|_,_|_⟩ <;>
    simp only [Fintype.sum_bool,path_weight,q,zz,sgn,Real.sin_neg,Real.cos_neg,
      Real.cos_two_mul',Real.sin_two_mul,Complex.ofReal_neg] <;>
    norm_num [-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem weighted_trace (β γ : ℝ) (D : ℕ) (u : Ends) :
    ∑ z, mass β γ D (path u z) * zz z u.1 =
      if u.1 = u.2 then (Real.cos (2*β) : ℂ)/2 else
        -Complex.I * (Real.sin (2*β) : ℂ)/2 * damping γ D := by
  simp only [mass,first,mul_right_comm (f _ _)
    (if u.1 = u.2 then (1:ℂ) else (Real.cos (2*γ/Real.sqrt D) : ℂ)^D),← Finset.sum_mul]
  rw [signed_trace]
  split <;> simp [damping]

theorem outer_positive (β γ : ℝ) (D : ℕ) :
    moment (mass β γ D) (middle 1) (left 0) =
      (Real.cos (2*β) : ℂ) - Complex.I * (Real.sin (2*β) : ℂ) * damping γ D := by
  rw [moment,sum_paths]
  change ∑ u : Ends, ∑ z, mass β γ D (path u z) * zz z u.1 = _
  simp only [weighted_trace]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num
  ring

theorem outer_negative (β γ : ℝ) (D : ℕ) :
    moment (mass β γ D) (middle 1) (right 0) =
      (Real.cos (2*β) : ℂ) + Complex.I * (Real.sin (2*β) : ℂ) * damping γ D := by
  have he : moment (mass β γ D) (middle 1) (right 0) =
      star (moment (mass β γ D) (middle 1) (left 0)) := by
    rw [moment,← (reverseEquiv 1).sum_comp,moment,star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [reverseEquiv,Equiv.coe_fn_mk,mass,reverse_middle,reverse_right,hd_reverse,
      reverse_weight,zz,star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [he,outer_positive]
  simp [damping,-Complex.ofReal_sin,-Complex.ofReal_cos]

end OneLayer

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
