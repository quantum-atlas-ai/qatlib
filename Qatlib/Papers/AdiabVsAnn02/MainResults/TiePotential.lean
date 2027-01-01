/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieProfile
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Location of the potential crossing with tied endpoint minima

For the same profile as the classical counterexample, reflection
lowers every left interior value when s is positive. The endpoints
tie only at the terminal interpolation. This observation is about
the limiting potential, without a spectral inference.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults

open Real Set
namespace Profile

/-- The limiting potential in Eq. (23) at a general leading profile. -/
def potential (g : ℝ → ℝ) (s θ : ℝ) :=
  2*(1-s)*(1-sin θ) + s*g ((1-cos θ)/2)

/-- The definition agrees exactly with the cubic specialization. -/
theorem cubic (q s θ : ℝ) : potential (gSym q) s θ = effectivePotential q θ s := by
  rw [potential,effectivePotential]
  congr 3
  ring

/-- Separated global minimum angles on the physical polar interval. -/
def Separated (g : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ x ∈ Ico (0:ℝ) (π/2), ∃ y ∈ Ioc (π/2) π,
    IsMinOn (potential g s) (Icc (0:ℝ) π) x ∧
    IsMinOn (potential g s) (Icc (0:ℝ) π) y

end Profile
namespace Annealing.Ties
open Profile
variable {s θ : ℝ}

private theorem mirror (hs : 0 < s) (hθ : θ ∈ Ioo (0:ℝ) (π/2)) :
    potential profile s (π-θ) < potential profile s θ := by
  have hc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
  have hd := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
    (by linarith [hθ.2,pi_pos] : θ ≤ π) hθ.1
  rw [cos_zero] at hd
  rw [potential,potential,sin_pi_sub,cos_pi_sub,right (by linarith : 1 ≤ 8*((1- -cos θ)/2))]
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ hs
  rcases le_total 1 (8*((1-cos θ)/2)) with h|h
  · rw [right h]
    linarith
  · linarith [left (by linarith) h]

private theorem endpoint (hs : s ∈ Ico (0:ℝ) 1) :
    ¬ IsMinOn (potential profile s) (Icc (0:ℝ) π) 0 := by
  let a := (1-s)/2
  have ha : 0 < a := by unfold a; linarith [hs.2]
  have hb : a < π/2 := by unfold a; linarith [hs.1,two_le_pi]
  have hc := cos_pos_of_mem_Ioo (x := a) ⟨by linarith [pi_pos],hb⟩
  have hd : 1-cos a ≤ sin a^2 := by
    nlinarith [sin_sq_add_cos_sq a,cos_le_one a]
  have he := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hf : sin a ≤ (1-s)/2 := sin_le ha.le
  intro hm
  have hu := hm (show π-a ∈ Icc (0:ℝ) π by constructor <;> linarith [pi_pos])
  change potential profile s 0 ≤ potential profile s (π-a) at hu
  unfold potential at hu
  rw [sin_zero,cos_zero,sub_self,zero_div,
    show profile 0=0 by norm_num [profile],sin_pi_sub,cos_pi_sub,
    right (by linarith : 1 ≤ 8*((1- -cos a)/2))] at hu
  have hh := mul_le_mul_of_nonneg_left hd hs.1
  have hl := mul_le_mul_of_nonneg_right hs.2.le (sq_nonneg (sin a))
  have hk := mul_le_mul_of_nonneg_right hf he.le
  linarith only [hu,hh,hl,hk,mul_pos (sub_pos.mpr hs.2) he]

/-- No interior interpolation value has the separated minima used
in the instanton argument. The argument also excludes the hot end. -/
theorem no_interior (hs : s ∈ Ico (0:ℝ) 1) : ¬ Separated profile s := by
  rintro ⟨x,hx,_,_,hm,_⟩
  rcases hs.1.eq_or_lt with h|h
  · subst s
    have ht := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1,pi_pos] :
      -(π/2) ≤ x) le_rfl hx.2
    rw [sin_pi_div_two] at ht
    have hu := hm (show π/2 ∈ Icc (0:ℝ) π by constructor <;> linarith [pi_pos])
    simp [potential] at hu
    linarith
  · rcases hx.1.eq_or_lt with e|e
    · subst x
      exact endpoint hs hm
    · exact (mirror h ⟨e,hx.2⟩).not_ge
        (hm (show π-x ∈ Icc (0:ℝ) π by constructor <;> linarith [hx.2,pi_pos]))

/-- At s = 1 the literal endpoint tie remains. The denominator
of the phase in Eq. (26b) contains the vanishing factor 1−s. -/
theorem endpoint_tie : Separated profile 1 := by
  refine ⟨0,⟨le_rfl,by linarith [pi_pos]⟩,π,⟨by linarith [pi_pos],le_rfl⟩,?_,?_⟩
  · intro y _
    simpa [potential] using minima.1 (show (1-cos y)/2 ∈ Icc (0:ℝ) 1 by
      constructor <;> linarith [cos_le_one y,neg_one_le_cos y])
  · intro y _
    simpa [potential] using minima.2.1 (show (1-cos y)/2 ∈ Icc (0:ℝ) 1 by
      constructor <;> linarith [cos_le_one y,neg_one_le_cos y])

end Annealing.Ties
end Qatlib.Papers.AdiabVsAnn02.MainResults
