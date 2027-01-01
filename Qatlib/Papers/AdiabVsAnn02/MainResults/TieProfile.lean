/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingObstruction
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A leading profile with tied minima on opposite sides

The last paragraph of p. 8 of arXiv:quant-ph/0201031v1 mentions a
global minimum on the left. Here a second global minimum on the
right wins at every finite size because of a bounded correction
permitted by Eq. (27). Both the smooth join and the correction are
away from the derivative test at half weight.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Barrier Filter Set
open scoped Topology
variable {n w : ℕ} {u : ℝ}

/-- A leading profile that agrees with the descending line except
in a short strip next to the left endpoint. -/
def profile (u : ℝ) := 1-u-(max (1-8*u) 0)^2

/-- The two pieces meet continuously. -/
theorem continuous : Continuous profile := by unfold profile; fun_prop

/-- The right branch is exactly linear. -/
theorem right (h : 1 ≤ 8*u) : profile u = 1-u := by
  simp [profile,max_eq_right (sub_nonpos.mpr h)]

/-- In particular the derivative in the paper is strictly negative. -/
theorem slope : HasDerivAt profile (-1) (1/2) := by
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) (1/2) := by
    simpa using (hasDerivAt_id' (1/2:ℝ)).const_sub 1
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (1/8:ℝ) < 1/2 by norm_num)] with x hx
  exact right (by linarith)

/-- On the short left branch the profile grows at least as fast
as seven times the distance to zero. -/
theorem left (hu : 0 ≤ u) (h : 8*u ≤ 1) : 7*u ≤ profile u := by
  rw [profile,max_eq_left (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]

private theorem profile_nonneg (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ profile u := by
  rcases le_total 1 (8*u) with h|h
  · rw [right h]; exact sub_nonneg.mpr hu.2
  · exact (mul_nonneg (by norm_num) hu.1).trans (left hu.1 h)

/-- Both endpoints are global minima. The existential location test
holds and the universal one fails. -/
theorem minima : IsMinOn profile (Icc (0:ℝ) 1) 0 ∧ IsMinOn profile (Icc (0:ℝ) 1) 1 ∧
    ¬ LeftMinima profile := by
  have h : IsMinOn profile (Icc (0:ℝ) 1) 1 := by
    intro x hx
    rw [right (show (1:ℝ) ≤ 8*1 by norm_num),sub_self]
    exact profile_nonneg hx
  refine ⟨?_,h,fun hl => ?_⟩
  · intro x hx
    rw [show profile 0 = 0 by norm_num [profile]]
    exact profile_nonneg hx
  · have := hl 1 ⟨zero_le_one,le_rfl⟩ h
    norm_num at this

/-- The cost of a string of weight w. A bounded perturbation lifts
the left endpoint without altering the leading profile. -/
def cost (n w : ℕ) := min ((n:ℝ)-w) (1+n*profile ((w:ℝ)/n))

/-- The order-one remainder at exponent one is uniform over weights. -/
theorem expansion : Expansion cost 1 profile := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro w _
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ)*profile ((w:ℝ)/n) ≤ (n:ℝ)-w := by
    have he : (n:ℝ)*(1-(w:ℝ)/n) = (n:ℝ)-w := by field_simp
    unfold profile
    rw [mul_sub,he]
    exact sub_le_self _ (by positivity)
  rw [Real.rpow_one,sub_self,Real.rpow_zero,one_mul,abs_le,cost]
  constructor
  · rw [le_sub_iff_add_le,le_min_iff]
    constructor <;> linarith
  · linarith [min_le_right ((n:ℝ)-w) (1+n*profile ((w:ℝ)/n))]

/-- Everywhere outside the exceptional strip the exact cost is
the number of zero bits. -/
theorem cost_right (hn : 0 < n) (hw : n ≤ 8*w) : cost n w = (n:ℝ)-w := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (1:ℝ) ≤ 8*((w:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact_mod_cast hw
  have he : (n:ℝ)*(1-(w:ℝ)/n) = (n:ℝ)-w := by field_simp
  rw [cost,right hh,he,min_eq_left (by linarith)]

/-- On the exceptional strip either the cost is still linear or
it is bounded below by one plus seven times the weight. -/
theorem cost_cases (hn : 0 < n) (w : ℕ) :
    cost n w = (n:ℝ)-w ∨ (8*w < n ∧ 1+7*(w:ℝ) ≤ cost n w) := by
  by_cases h : n ≤ 8*w
  · exact Or.inl (cost_right hn h)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : 8*((w:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact_mod_cast le_of_not_ge h
  have he : (n:ℝ)*(7*((w:ℝ)/n)) = 7*w := by field_simp
  have hu := mul_le_mul_of_nonneg_left (left (by positivity) hh) hp.le
  rw [he] at hu
  unfold cost
  rcases le_total ((n:ℝ)-w) (1+n*profile ((w:ℝ)/n)) with hf|hf
  · exact Or.inl (min_eq_left hf)
  · rw [min_eq_right hf]
    exact Or.inr ⟨lt_of_not_ge h,by linarith⟩

/-- The unique optimal layer at every positive size is the far
right endpoint. -/
theorem optimum (hn : 0 < n) (hw : w ≤ n) : cost n w = 0 ↔ w = n := by
  constructor
  · intro h
    rcases cost_cases hn w with hx|hx
    · exact_mod_cast (sub_eq_zero.mp (hx.symm.trans h)).symm
    · linarith [hx.2,Nat.cast_nonneg (α := ℝ) w]
  · intro h
    exact (cost_right hn (by omega : n ≤ 8*w)).trans (by rw [h,sub_self])

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
