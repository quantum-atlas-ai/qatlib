/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Readout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The one-layer messages as a check on the finite-degree prefactor

Keep the two outer spins and sum over the central spin separately.
This evaluates the first message without expanding the double path
sum or assuming any of the angles are nonzero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

namespace OneLayer


/-- The forward and backward spins for one layer. -/
abbrev Ends := Bool × Bool

/-- The third spin in the representation below is the central one. -/
def path (u : Ends) (z : Bool) : Bits 1 :=
  fun i => if i.val = 0 then u.1 else if i.val = 2 then u.2 else z

def paths : (Ends × Bool) ≃ Bits 1 where
  toFun a := path a.1 a.2
  invFun a := ((a 0,a 2),a 1)
  left_inv _ := rfl
  right_inv a := by
    funext i
    fin_cases i <;> rfl

theorem sum_paths (g : Bits 1 → ℂ) :
    ∑ a, g a = ∑ u, ∑ z, g (path u z) := by
  rw [← paths.sum_comp g,Fintype.sum_prod_type]
  rfl

/-- Single real angle for a one-layer schedule. -/
def angle (x : ℝ) : Fin 1 → ℝ := fun _ => x

theorem path_weight (β : ℝ) (u : Ends) (z : Bool) :
    f (angle β) (path u z) = (1/2:ℂ) * (q β u.1 z * q (-β) z u.2) := by
  rw [paired,Fintype.prod_unique]
  rfl

private theorem circle (β : ℝ) :
    (Real.cos β : ℂ)^2 + (Real.sin β : ℂ)^2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq β

/-- Summing over the central spin retains only equal outer spins. -/
theorem trace_weight (β : ℝ) (u : Ends) :
    ∑ z, f (angle β) (path u z) = if u.1 = u.2 then 1/2 else 0 := by
  rcases u with ⟨_|_,_|_⟩ <;>
    simp only [Fintype.sum_bool,path_weight,q,Real.sin_neg,Real.cos_neg,Complex.ofReal_neg] <;>
    norm_num [-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    ring_nf <;> rw [Complex.I_sq] <;> linear_combination circle β / 2

/-- Phase coordinate of the interaction between two pairs of outer spins. -/
def phase (γ : ℝ) (D : ℕ) (u v : Ends) : ℝ :=
  γ * (sgn u.1 v.1 - sgn u.2 v.2) / Real.sqrt D

theorem path_phase (γ : ℝ) (D : ℕ) (u v : Ends) (x y : Bool) :
    dot (Gamma (angle γ)) (path u x) (path v y) / Real.sqrt D = phase γ D u v := by
  rw [dot_layers,Fintype.sum_unique]
  rfl

/-- On the first pass each unequal pair is damped by one cosine per
branch. Equal pairs retain unit weight. -/
theorem first (β γ : ℝ) (D : ℕ) (u : Ends) (z : Bool) :
    HD (angle β) (angle γ) D 1 (path u z) =
      if u.1 = u.2 then 1 else (Real.cos (2*γ/Real.sqrt D) : ℂ)^D := by
  rw [hd_step,sum_paths]
  have he (a : Bits 1) : HD (angle β) (angle γ) D 0 a = 1 := rfl
  simp only [kernel,path_phase,he,mul_one,← Finset.sum_mul,trace_weight]
  have hn : γ * (-1 - 1) / Real.sqrt D = -(2 * γ / Real.sqrt D) := by ring
  have hp : γ * (1 - -1) / Real.sqrt D = 2 * γ / Real.sqrt D := by ring
  rcases u with ⟨_|_,_|_⟩ <;>
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,phase,sgn] <;>
    norm_num [hn,hp,-Complex.ofReal_cos] <;> ring_nf <;> rw [Real.cos_neg] <;> ring

end OneLayer

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
