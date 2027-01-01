/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Form
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unit vector of the exact minimizing root block
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {l o : ℕ}

/-- Unit vector in the local ground direction of a root block with ratio r. -/
def direction (r : ℝ) : ℝ × ℝ := (r/√(1+r^2),1/√(1+r^2))

/-- Unit length of the selected local direction. -/
theorem direction_unit (r : ℝ) : mass₂ (direction r) = 1 := by
  simp only [direction,mass₂,div_pow,one_pow,sq_sqrt (by positivity : 0 ≤ 1+r^2)]
  field_simp
  ring

/-- The selected local direction costs no excitation penalty. -/
theorem direction_zero (r : ℝ) : deviation r (direction r) = 0 := by
  simp [direction,deviation,div_eq_mul_inv]

/-- Decompose the squared norm into its components parallel and perpendicular
to a local minimizing direction. -/
theorem direction_loss (r : ℝ) (v : ℝ × ℝ) :
    mass₂ v-pair₂ (direction r) v^2 = deviation r v^2/(1+r^2) := by
  have he : pair₂ (direction r) v = (r*v.1+v.2)/√(1+r^2) := by
    simp only [pair₂,direction,div_mul_eq_mul_div,one_mul,add_div]
  rw [he,div_pow,sq_sqrt (by positivity),deviation,mass₂]
  field_simp
  ring

/-- Contraction under projection onto the selected direction. -/
theorem direction_contract (r : ℝ) (v : ℝ × ℝ) : pair₂ (direction r) v^2 ≤ mass₂ v :=
  sub_nonneg.mp ((direction_loss r v).symm ▸
    (show 0 ≤ deviation r v^2/(1+r^2) by positivity))

/-- Chord length of the unit curve is at most twice the change in ratio. -/
theorem direction_distance (ha : 0 < a) (hb : 0 < b) :
    mass₂ (direction a-direction b) ≤ 2*(a-b)^2 := by
  have hr : 0 ≤ pair₂ (direction a) (direction b) := by unfold pair₂ direction;dsimp;positivity
  have hu := direction_contract a (direction b)
  rw [direction_unit,← one_pow 2] at hu
  have hh := (sq_le_sq₀ hr zero_le_one).mp hu
  have ht : mass₂ (direction a-direction b) = 2-2*pair₂ (direction a) (direction b) := by
    have h₁ := direction_unit a
    have h₂ := direction_unit b
    simp only [mass₂,Prod.fst_sub,Prod.snd_sub,pair₂] at *
    linarith only [h₁,h₂]
  rw [ht]
  have hv : deviation a (direction b) = (b-a)/√(1+b^2) := by
    simp only [deviation,direction,← mul_div_assoc,mul_one,sub_div]
  have he := direction_loss a (direction b)
  rw [direction_unit,hv,div_pow,sq_sqrt (by positivity),div_div,sub_sq_comm b] at he
  have hp : (a-b)^2/((1+b^2)*(1+a^2)) ≤ (a-b)^2 :=
    div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))
  linarith only [he,hp,mul_nonneg hr (sub_nonneg.mpr hh)]

/-- An exact formula for the two-component difference of successive lifted amplitudes. -/
theorem lift_distance (a b x y : ℝ) :
    mass₂ (y • direction b-x • direction a) =
      (y-x)^2+x*y*mass₂ (direction b-direction a) := by
  have h₁ := direction_unit a
  have h₂ := direction_unit b
  simp only [mass₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination (x^2-x*y) * h₁ + (y^2-x*y) * h₂

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
