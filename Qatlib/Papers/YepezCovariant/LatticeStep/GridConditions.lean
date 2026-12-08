/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.YepezCovariant.LatticeStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Finite-cell conditions for one longitudinal mode

[YepezCovariant2011], Eqs. (17a)–(19d) and (22). The principal collision and
cosine branches permit a positive spatial cell to be constructed for a
given positive momentum. Requiring the same cell for distinct momenta,
or equating the cell to the time step in (22), imposes further conditions.
-/

@[expose] public section

namespace Qatlib.Papers.YepezCovariant

open Qatlib.Papers.YepezCovariant

/-- Principal positive-momentum spatial cell selected by Eq. (17a). -/
noncomputable def principalCell (p m t : ℝ) : ℝ :=
  Real.arcsin (p*t / collisionCosine (m*t)) / p

/-- For a single positive momentum with positive time step and real on-shell
energy on the principal branch, there is a positive cell length satisfying
both finite-grid equations. -/
theorem single_mode_cell {p m E t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hon : E ^ 2 = p ^ 2 + m ^ 2) (hEt : |E * t| ≤ 1) :
    0 < principalCell p m t ∧
      collisionCosine (m * t) * Real.sin (principalCell p m t * p) = p * t ∧
      collisionCosine (m * t) * Real.cos (principalCell p m t * p) = Real.sqrt (1 - (E * t) ^ 2) := by
  let c := collisionCosine (m * t)
  have hEt' := abs_le.mp hEt
  have hE : (E * t) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hEt'.2) (show 0 ≤ 1 + E * t by linarith [hEt'.1])]
  have hparts : (E * t) ^ 2 = (p * t) ^ 2 + (m * t) ^ 2 := by
    simp only [mul_pow, hon, add_mul]
  have hpt : 0 < p * t := mul_pos hp ht
  have hrad : 0 < 1 - (m * t) ^ 2 := by nlinarith [sq_pos_of_pos hpt]
  have hc : 0 < c := Real.sqrt_pos.mpr hrad
  have hcs : c ^ 2 = 1 - (m * t) ^ 2 := Real.sq_sqrt hrad.le
  have hratio : p * t / c ≤ 1 := by
    apply (div_le_one hc).mpr
    nlinarith [sq_nonneg (p * t - c)]
  let a := Real.arcsin (p * t / c)
  have hapos : 0 < a := Real.arcsin_pos.mpr (div_pos hpt hc)
  have hsin : Real.sin a = p * t / c :=
    Real.sin_arcsin (by linarith [div_pos hpt hc]) hratio
  change 0 < a / p ∧ c * Real.sin (a / p * p) = p * t ∧ c * Real.cos (a / p * p) = _
  refine ⟨div_pos hapos hp, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hp.ne', hsin]
    field_simp
  · rw [div_mul_cancel₀ _ hp.ne']
    have hs : c * Real.sin a = p * t := by rw [hsin]; field_simp
    have htrig := Real.sin_sq_add_cos_sq a
    have hrad' : 0 ≤ 1 - (E * t) ^ 2 := by linarith
    have hcos : 0 ≤ Real.cos a := Real.cos_arcsin_nonneg _
    have hsq : (c * Real.cos a) ^ 2 = 1 - (E * t) ^ 2 := by
      nlinarith only [congrArg (fun z : ℝ => z ^ 2) hs,
        congrArg (fun z : ℝ => c ^ 2 * z) htrig, hcs, hparts]
    rw [← hsq, Real.sqrt_sq (mul_nonneg hc.le hcos)]

/-- With zero mass, exact linear matching (17a) for momenta 1 and 2 on a
single spatial cell forces a zero time step. -/
theorem shared_massless_cell {ℓ t : ℝ}
    (h₁ : Real.sin ℓ = t) (h₂ : Real.sin (2 * ℓ) = 2 * t) : t = 0 := by
  rw [Real.sin_two_mul, h₁] at h₂
  by_contra ht
  have hcos : Real.cos ℓ = 1 := by
    have h : 2 * t * (Real.cos ℓ - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ht))
  have htrig := Real.sin_sq_add_cos_sq ℓ
  rw [h₁, hcos] at htrig
  nlinarith [sq_pos_of_ne_zero ht]

/-- Even at rest with unit mass the matched step in (17) does not force
(22) for equal positive space and time cells, down to arbitrarily small t. -/
theorem rest_equal_cell_gap {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    collisionCosine t * Real.sin (t * 0) = 0 * t ∧
      collisionCosine t * Real.cos (t * 0) = Real.sqrt (1 - t ^ 2) ∧
      Real.sqrt (1 - t ^ 2) < Real.cos t := by
  refine ⟨by simp, by simp [collisionCosine], ?_⟩
  have hpos := Real.pi_gt_three
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith, by linarith⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hlt := Real.sin_lt ht
  apply (Real.sqrt_lt' hc).mpr
  nlinarith [Real.sin_sq_add_cos_sq t, mul_pos (sub_pos.mpr hlt) (add_pos ht hs)]

end Qatlib.Papers.YepezCovariant
