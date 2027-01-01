/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Normalized
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.PositivePair
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.PositiveNegative
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.NegativePositive
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.NegativePair

@[expose] public section

/-!
# The shifted determinant is positive for every three circle points

The absolute values determine a point in a closed projective chart.
Two sign choices recover the invariant products. This construction permits
zero coordinates and avoids division by a sine or cosine.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

private theorem sign_choice (x : ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩

/-- All sign choices give positive homogeneous determinants on the closed chart. -/
theorem all_charts {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    {p : Coordinates} (hp : Admissible p) : 0 < homogeneous σ ρ p := by
  rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl
  · simpa only [Int.cast_one] using original_chart both_positive hp
  · simpa only [Int.cast_one,Int.cast_neg] using original_chart first_positive hp
  · simpa only [Int.cast_one,Int.cast_neg] using original_chart second_positive hp
  · simpa only [Int.cast_one,Int.cast_neg] using original_chart both_negative hp

private theorem pair_absolute {x y : ℝ} (h : x^2 + y^2 = 1) :
    0 ≤ |x| ∧ 0 ≤ |y| ∧ 0 < |x| + |y| := by
  refine ⟨abs_nonneg _,abs_nonneg _,?_⟩
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by intro hy; simp [hx,hy] at h
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hy)
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (abs_nonneg _)

/-- The rational half-angle chart reaches every nonnegative pair on the
unit circle, including both endpoints. -/
theorem first_pair {s q : ℝ} (h : s^2+q^2 = 1) :
    let x := 1+|q|-|s|
    let X := |s|
    let E := (1+|q|)*2
    (0 ≤ x ∧ 0 ≤ X ∧ 0 < x+X) ∧
      X*(x+X)*2 = |s| * E ∧ x^2+x*X*2 = |q| * E ∧ x^2+x*X*2+X^2*2 = E := by
  intro x X E
  have hh : |s|^2+|q|^2 = 1 := by rw [sq_abs,sq_abs,h]
  have hl : |s| ≤ 1 := by nlinarith only [hh,sq_nonneg |q|]
  unfold x X E
  exact ⟨⟨by linarith [abs_nonneg q],abs_nonneg _,by linarith [abs_nonneg q]⟩,
    by ring,by nlinarith only [hh],by nlinarith only [hh]⟩

/-- The determinant certificate holds on the full domain of the first mixer
and both cost angles, without restricting the signs of any coordinates. -/
theorem shifted_positive {u v s q C S : ℝ} (hu : u^2+v^2 = 1)
    (hs : s^2+q^2 = 1) (hc : C^2+S^2 = 1) : 0 < shifted u v s q C S := by
  obtain ⟨σ,hσ,hp⟩ := sign_choice (s*u*v)
  obtain ⟨ρ,hρ,hr⟩ := sign_choice (s*q*C*S)
  have h₁ : σ * |s| * |u| * |v| = s*u*v := by
    simp only [abs_mul] at hp
    simpa only [mul_assoc] using hp
  have h₂ : |s| * |q| * |C| * (|S| * ρ) = s*q*C*S := by
    simp only [abs_mul] at hr
    rw [← hr]
    ring
  have h₃ : (|S| * ρ)^2 = S^2 := by
    rw [mul_pow,sq_abs]
    rcases hρ with rfl | rfl <;> norm_num
  have hu' : |u|^2+|v|^2 = 1 := by rw [sq_abs,sq_abs,hu]
  have hc' : |C|^2+(|S| * ρ)^2 = 1 := by rw [sq_abs,h₃,hc]
  let E := (1+|q|)*2
  let p : Coordinates := ⟨1+|q|-|s|,|s|,|u|,|v|,|C|,|S|⟩
  obtain ⟨hf,ha,hg,he⟩ := first_pair hs
  have hd := all_charts hσ hρ (p := p) ⟨hf,pair_absolute hu,pair_absolute hc⟩
  rw [homogeneous_eq] at hd
  dsimp only [p] at hd
  rw [he,ha,hg,clear_denominator σ E _ _ _ _ _ _ hu' hc'] at hd
  simp only [sq_abs,h₁,h₂,h₃] at hd
  rw [shifted_eq]
  exact pos_of_mul_pos_right hd (by unfold E; positivity)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
