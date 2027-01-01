/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushCritical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact classification of Figure 8

The potential in Eq. (45) has a unique symmetric minimum for the
first phase and two exchanged minima in the second phase. At s = 1
the endpoint is degenerate along the outer edges. These statements
concern the effective potential only.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation

open Real

private theorem smaller_product {t : ℝ} (ht : ratioAtSplit < t) :
    (√(1+t^2))⁻¹ < productAtSplit := by
  have hp := product_pos
  have hz := root_pos
  have h : 2 < t*rootAtSplit := (div_lt_iff₀ hz).mp ht
  have hx := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,show rootAtSplit^2 = productAtSplit from sq_sqrt hp.le] at hx
  have hb : 1 < (1+t^2)*productAtSplit^2 := by
    linarith [product_identity,mul_lt_mul_of_pos_right hx hp]
  rw [inv_lt_iff_one_lt_mul₀ (by positivity : (0:ℝ) < √(1+t^2))]
  apply (sq_lt_sq₀ zero_le_one (by positivity)).mp
  rw [one_pow,mul_pow,sq_sqrt (by positivity)]
  simpa [mul_comm] using hb

/-- The two positive roots are distinct precisely on this side of
the split, and both yield angles in the physical sector. -/
theorem asymmetric_roots {t : ℝ} (ht : ratioAtSplit < t) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ (x+y)^2+(x*y)^2=1 ∧ x+y=t*(x*y) := by
  let v := (√(1+t^2))⁻¹
  let u := t*v
  have ht' : 0 < t := (div_pos zero_lt_two root_pos).trans ht
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := mul_pos ht' hv
  have he : u^2+v^2 = 1 := by
    unfold u v
    rw [mul_pow,inv_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have hd : 0 < u^2-4*v := by
    have hx : v < productAtSplit := smaller_product ht
    linarith [product_identity,pow_lt_pow_left₀ hx hv.le (by decide : (2:ℕ) ≠ 0)]
  have h₁ : √(u^2-4*v) < u := (sqrt_lt hd.le hu.le).mpr (by linarith)
  have h₂ : u < 1 := by nlinarith [sq_pos_of_pos hv]
  have h₃ := sqrt_pos.mpr hd
  let x := (u-√(u^2-4*v))/2
  let y := (u+√(u^2-4*v))/2
  have hx : 0 < x := by unfold x; linarith
  have hxy : x < y := by unfold x y; linarith
  have hy : y < 1 := by unfold y; linarith
  have hs : x+y = u := by unfold x y; ring
  have hp : x*y = v := by unfold x y; linarith [sq_sqrt hd.le]
  exact ⟨x,y,hx,hxy,hy,by rw [hs,hp,he],by rw [hs,hp]⟩

/-- For all s from zero through the bifurcation, the unique minimizing
pair in the polar square has equal angles. The quartic provides its
location without the numerical fit. -/
theorem before {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) critical) :
    ∃ z ∈ Set.Icc rootAtSplit 1, z^4 + 2*(s/(1-s))*z^3 = 1 ∧
      angle z ∈ Set.Icc (0:ℝ) π ∧
      ∀ α ∈ Set.Icc (0:ℝ) π, ∀ θ ∈ Set.Icc (0:ℝ) π,
        Minimum s α θ ↔ α = angle z ∧ θ = angle z := by
  have h₁ : s < 1 := by linarith [hs.2,critical_bracket.2]
  obtain ⟨z,hz,he,hd⟩ := symmetric_root (div_nonneg hs.1 (sub_pos.mpr h₁).le)
    ((before_iff h₁).mpr hs.2)
  have hp := root_pos.trans_le hz.1
  refine ⟨z,hz,he,angle_range hp.le,?_⟩
  intro α ha θ hb
  rw [minimum_iff h₁ (symmetric_sharp hp he hd),match_iff ha hb,or_self]

/-- For interpolation strictly between the split and one there are
exactly two minimizing pairs. They are exchanged and lie off the
diagonal. The sum and product equations determine their locations. -/
theorem after {s : ℝ} (hs : s ∈ Set.Ioo critical 1) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ angle y < angle x ∧
      (x+y)^2+(x*y)^2=1 ∧ x+y=s/(1-s)*(x*y) ∧
      ∀ α ∈ Set.Icc (0:ℝ) π, ∀ θ ∈ Set.Icc (0:ℝ) π,
        Minimum s α θ ↔
          (α = angle x ∧ θ = angle y) ∨ (α = angle y ∧ θ = angle x) := by
  have ht : ratioAtSplit < s/(1-s) := lt_of_not_ge fun h => hs.1.not_ge ((before_iff hs.2).mp h)
  obtain ⟨x,y,hx,hxy,hy,he,h⟩ := asymmetric_roots ht
  have hu := hx.trans hxy
  have hr := asymmetric_sharp (add_pos hx hu) (mul_pos hx hu) he h
  refine ⟨x,y,hx,hxy,hy,?_,he,h,?_⟩
  · unfold angle
    linarith [arctan_strictMono hxy]
  · intro α ha θ hb
    rw [minimum_iff hs.2 hr,match_iff ha hb]

/-- At the exact endpoint one angle alone can make the product penalty
vanish. The two isolated minima apply only to the open second phase. -/
theorem endpoint (α θ : ℝ) :
    Minimum 1 α θ ↔ cos (α/2) = 0 ∨ cos (θ/2) = 0 := by
  constructor
  · intro h
    have ht := h π 0
    rw [bushPotential] at ht
    have hz : bushPotential π 0 1 = 0 := by simp [bushPotential]
    rw [hz] at ht
    by_contra! hc
    have hp := mul_pos (sq_pos_of_ne_zero hc.1) (sq_pos_of_ne_zero hc.2)
    linarith
  · intro h a b
    have hp : bushPotential α θ 1 = 0 := by rcases h with h|h <;> simp [bushPotential,h]
    rw [hp,bushPotential]
    simp only [sub_self,zero_mul,zero_add,mul_one]
    positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation
