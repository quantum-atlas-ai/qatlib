/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.KitaevReadout.EigenphaseHadamardTest

@[expose] public section

/-!
# Comparing integer coordinates to the octant thresholds

[Kitaev1995], Lemma 10. In a nonnegative quadrant, the nearest of the
three adjacent centers is decided by integer squares. Each selected
center is within half an octant of the complex argument.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Chooses an axis or the diagonal of the nonnegative quadrant by
comparing three integer squares. -/
def phaseQuarterOctant (x y : ℤ) : Fin 3 :=
  if (x+y)^2 ≤ 2*x^2 then 0 else if (x+y)^2 ≤ 2*y^2 then 2 else 1

/-- Sine and its argument have the same nonnegativity on the open principal period. -/
private theorem phase_sin_nonneg_iff (t : ℝ) (h₁ : -Real.pi < t) (h₂ : t < Real.pi) :
    0 ≤ Real.sin t ↔ 0 ≤ t := by
  constructor
  · intro ht
    by_contra h
    exact (not_lt_of_ge ht) (Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge h) h₁)
  · exact fun ht => Real.sin_nonneg_of_nonneg_of_le_pi ht h₂.le

/-- Sine and its argument have the same nonpositivity on the open principal period. -/
private theorem phase_sin_nonpos_iff (t : ℝ) (h₁ : -Real.pi < t) (h₂ : t < Real.pi) :
    Real.sin t ≤ 0 ↔ t ≤ 0 := by
  constructor
  · intro ht
    by_contra h
    exact (not_lt_of_ge ht) (Real.sin_pos_of_pos_of_lt_pi (lt_of_not_ge h) h₂)
  · exact fun ht => Real.sin_nonpos_of_nonpos_of_neg_pi_le ht h₁.le

/-- A complex number in the nonnegative quadrant has argument between the
horizontal and vertical axes. -/
theorem phase_quarter_arg_bounds (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let θ := Complex.arg ⟨(x : ℝ), (y : ℝ)⟩
    0 ≤ θ ∧ θ ≤ Real.pi/2 := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hyR : (0 : ℝ) ≤ y := by exact_mod_cast hy
  exact ⟨Complex.arg_nonneg_iff.mpr hyR,
    Complex.arg_le_pi_div_two_iff.mpr (.inl hxR)⟩

/-- The integer threshold rule stays within `π/8` of the actual argument,
including the zero vector and both ties between neighboring centers. -/
theorem phase_quarter_octant_close (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((phaseQuarterOctant x y).val : ℝ)*Real.pi/4 - Complex.arg ⟨(x : ℝ), (y : ℝ)⟩| ≤
      Real.pi/8 := by
  let z : ℂ := ⟨(x : ℝ), (y : ℝ)⟩
  let θ := z.arg
  have hπ : 0 < Real.pi := Real.pi_pos
  by_cases hz : z = 0
  · have hxr := congrArg Complex.re hz
    have hyr := congrArg Complex.im hz
    change (x : ℝ) = 0 at hxr
    change (y : ℝ) = 0 at hyr
    have hx0 : x = 0 := by exact_mod_cast hxr
    have hy0 : y = 0 := by exact_mod_cast hyr
    subst x
    subst y
    have h8 : 0 ≤ Real.pi/8 := by positivity
    simpa [phaseQuarterOctant, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using h8
  let R := ‖z‖
  have hR : 0 < R := norm_pos_iff.mpr hz
  have hR2 : 0 < R^2 := pow_pos hR _
  obtain ⟨hθ₀, hθ₁⟩ := phase_quarter_arg_bounds x y hx hy
  have hθ0 : 0 ≤ θ := hθ₀
  have hθ1 : θ ≤ Real.pi/2 := hθ₁
  have hcos : Real.cos θ = (x : ℝ)/R := Complex.cos_arg hz
  have hsin : Real.sin θ = (y : ℝ)/R := Complex.sin_arg z
  let C := Real.cos (2*θ)
  let S := Real.sin (2*θ)
  have hpre : 2*θ = θ+θ := by ring
  have ha : (C-S)*R^2 = 2*(x : ℝ)^2-((x : ℝ)+(y : ℝ))^2 := by
    dsimp only [C, S]
    rw [hpre, Real.cos_add, Real.sin_add, hcos, hsin]
    field_simp
    ring
  have hb : (C+S)*R^2 = ((x : ℝ)+(y : ℝ))^2-2*(y : ℝ)^2 := by
    dsimp only [C, S]
    rw [hpre, Real.cos_add, Real.sin_add, hcos, hsin]
    field_simp
    ring
  let A : ℝ := Real.sqrt 2 / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hsinA : Real.sin (Real.pi/4-2*θ) = A*(C-S) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    dsimp only [A, C, S]
    ring
  have hsinB : Real.sin (3*Real.pi/4-2*θ) = A*(C+S) := by
    rw [show 3*Real.pi/4-2*θ = (Real.pi/4-2*θ)+Real.pi/2 by ring,
      Real.sin_add_pi_div_two, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    dsimp only [A, C, S]
    ring
  have hlow : (x+y)^2 ≤ 2*x^2 ↔ θ ≤ Real.pi/8 := by
    calc
      _ ↔ ((x : ℝ)+(y : ℝ))^2 ≤ 2*(x : ℝ)^2 := by norm_cast
      _ ↔ 0 ≤ (C-S)*R^2 := by rw [ha, sub_nonneg]
      _ ↔ 0 ≤ C-S := mul_nonneg_iff_of_pos_right hR2
      _ ↔ 0 ≤ Real.sin (Real.pi/4-2*θ) := by rw [hsinA, mul_nonneg_iff_of_pos_left hA]
      _ ↔ 0 ≤ Real.pi/4-2*θ := phase_sin_nonneg_iff _ (by linarith) (by linarith)
      _ ↔ _ := by constructor <;> intro h <;> linarith
  have hhigh : (x+y)^2 ≤ 2*y^2 ↔ 3*Real.pi/8 ≤ θ := by
    calc
      _ ↔ ((x : ℝ)+(y : ℝ))^2 ≤ 2*(y : ℝ)^2 := by norm_cast
      _ ↔ (C+S)*R^2 ≤ 0 := by rw [hb, sub_nonpos]
      _ ↔ C+S ≤ 0 := by
        simpa only [zero_mul] using
          (show (C+S)*R^2 ≤ 0*R^2 ↔ C+S ≤ 0 from mul_le_mul_iff_left₀ hR2)
      _ ↔ Real.sin (3*Real.pi/4-2*θ) ≤ 0 := by
        rw [hsinB]
        symm
        simpa only [mul_zero] using
          (show A*(C+S) ≤ A*0 ↔ C+S ≤ 0 from mul_le_mul_iff_right₀ hA)
      _ ↔ 3*Real.pi/4-2*θ ≤ 0 := phase_sin_nonpos_iff _ (by linarith) (by linarith)
      _ ↔ _ := by constructor <;> intro h <;> linarith
  change |((phaseQuarterOctant x y).val : ℝ)*Real.pi/4-θ| ≤ _
  unfold phaseQuarterOctant
  split
  · rename_i h
    have hh := hlow.mp h
    norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i h
    have hh := not_le.mp (fun he => h (hlow.mpr he))
    split
    · rename_i h'
      have hh' := hhigh.mp h'
      norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rename_i h'
      have hh' := not_le.mp (fun he => h' (hhigh.mpr he))
      norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
