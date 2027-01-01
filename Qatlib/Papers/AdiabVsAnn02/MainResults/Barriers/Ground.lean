/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The ground trial and its reference-shift allowance

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- The mesh can resolve both the absolute reference and the scale r.
The choice may depend on each fixed value of the quadratic coefficient. -/
theorem choose_mesh (hr : 6 ≤ r) (E : ℝ) :
    ∃ m : ℕ, (1000:ℝ) ≤ m ∧ E ≤ 0.001*r*(m:ℝ)^2 ∧
      ∃ h : ℝ, 0 < h ∧ h^2*((m:ℝ)^2*r) = 1 ∧ ((m:ℝ)+1)*h ≤ 0.5 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1000 E)
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hm
  have hp : (0:ℝ) < m := by linarith
  have hs : 0 < r := by linarith
  refine ⟨m,hu.le,?_, 1/((m:ℝ)*√r),by positivity,?_,?_⟩
  · have hh : (1000:ℝ)*m ≤ (m:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hu.le hp.le]
    linarith only [hh,hv,hp,mul_le_mul_of_nonneg_right hr (sq_nonneg (m:ℝ))]
  · rw [div_pow,one_pow,mul_pow,sq_sqrt hs.le]
    field_simp
  have hu' : 2.2 ≤ √r := by
    nlinarith only [sq_sqrt hs.le,sqrt_nonneg r,hr]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left hu' hp.le]

/-- The interpolation cost of the two linear slopes on the chosen mesh. -/
theorem roof_energy (hm : (1000:ℝ) ≤ m) (hr : 0 < r)
    (he : E ≤ 0.001*r*(m:ℝ)^2) (hh : 0 < h) (hs : h^2*((m:ℝ)^2*r) = 1)
    (t : ℝ) :
    (centered t m hh).cost (envelope E r m) (roof m) ≤
      (E+0.29*r)*capacity (2*m) (roof m) := by
  have heq : kineticRate/h^2 = kineticRate*((m:ℝ)^2*r) := by
    rw [div_eq_iff (by positivity),mul_assoc,mul_comm _ (h^2),hs,mul_one]
  rw [Grid.cost,centered,heq]
  refine le_trans ?_ (roof_quotient hm hr he)
  apply add_le_add_left
  simp only [weighted,envelope,add_mul,mul_assoc,sum_add_distrib,← mul_sum,mass₁]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (roof_moment_le hm) (by positivity)

/-- A single real Dirichlet trial is sufficient for the ground-level
test, including the negative unit coefficient. -/
theorem one_column (hf : Dirichlet D.last f) (hu : 0 < capacity D.last f)
    (hc : D.Covers (time a) (shiftBy (time a)) c)
    (he : D.cost c f ≤ L*capacity D.last f) :
    L ∈ candidates false (time a) (shiftBy (time a)) := by
  refine ⟨D,c,f,f,_,hc,hf,hf,hu,?_⟩
  intro x y hxy
  have hy := hxy.2 rfl
  have hx : x^2 = 1 := by simpa [hy] using hxy.1
  simp only [hy,zero_smul,add_zero]
  have hj : jumps D.last (x • f) = jumps D.last f := by
    simp only [jumps,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,hx,one_mul]
  simpa only [Grid.cost,capacity,weighted,mass₁,hj,Pi.smul_apply,smul_eq_mul,mul_pow,hx,
    one_mul,le_refl,true_and] using he

/-- The envelope and the exact tent moments give a uniform upper level
with no dependence on the reference shift in the conclusion. -/
theorem LocalBound.ground (hb : LocalBound a t r) (hr : 6 ≤ r) :
    energy false a ≤ quartic a t+0.29*r := by
  have hp : 0 < r := by linarith
  obtain ⟨m,hm,he,h,hh,hs,ht⟩ := choose_mesh hr (quartic a t+origin a)
  have hu : (0:ℝ) < m := by linarith
  have hc := hb.covers hh hp hu hs ht
  have hj : 0 < capacity (2*m) (roof m) :=
    lt_of_lt_of_le (by positivity) (roof_capacity hm)
  rw [energy,sub_le_iff_le_add,add_right_comm]
  exact scalar_le (one_column (roof_end m) hj hc (roof_energy hm hp he hh hs t))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
