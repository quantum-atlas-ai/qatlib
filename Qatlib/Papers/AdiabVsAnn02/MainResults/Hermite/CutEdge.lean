/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Cut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the scalar cutoff gradients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

private theorem localized (he : 0 < ε) (ht : x ∈ Set.Icc (0:ℝ) 1)
    (hv : (x-y)^2 ≤ ε^2*h^2) (a b : ℝ) :
    (x*b-y*a)^2 ≤ (1+ε)*((b-a)^2+ε*h^2*a^2) := by
  have hh := mul_le_of_le_one_left (sq_nonneg (b-a)) (pow_le_one₀ ht.1 ht.2 (n := 2))
  have hu := mul_le_mul_of_nonneg_right hv (sq_nonneg a)
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ε*(1+ε)),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+ε),
    sq_nonneg (ε*x*(b-a)-(x-y)*a)]

/-- The scaled cutoff changes by at most ε times the spacing. -/
theorem cutoff_step (_hs : 0 < σ) (he : 0 < ε) (n i : ℕ) :
    (tent ε (location n σ (i+1))-tent ε (location n σ i))^2 ≤ ε^2*spacing n σ^2 := by
  have ha := tent_diff he.le (location n σ (i+1)) (location n σ i)
  have hb := tent_diff he.le (location n σ i) (location n σ (i+1))
  rw [abs_sub_comm] at hb
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith only [hb],ha⟩) 2
  rw [sq_abs,mul_pow,sq_abs,location_add,Nat.cast_one,one_mul,add_sub_cancel_left] at ht
  rw [location_add,Nat.cast_one,one_mul]
  exact ht

/-- Comparison of one localized difference to a physical spin bond.
Only the active region needs a positive lower bound on the stiffness. -/
theorem cut_edge (hs : 0 < σ) (he : 0 < ε) (hh : spacing n σ ≤ 1)
    (hc : |location n σ i| ≤ 1/ε+1 → kineticRate ≤ (1+ε)*intensity n i) (f : ℕ → ℝ) :
    kineticRate/spacing n σ^2*(cut n σ ε f (i+1)-cut n σ ε f i)^2 ≤
      (1+ε)^2*(slope σ*Coherent.edge n i*(f (i+1)-f i)^2)+
        (1+ε)*kineticRate*ε*f i^2 := by
  have hk := kinetic_pos
  have hm := spacing_pos n hs
  by_cases hi : |location n σ i| ≤ 1/ε+1
  · have hv := localized he (tent_unit he.le _) (cutoff_step hs he n i) (f i) (f (i+1))
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ kineticRate/spacing n σ^2)).trans
    rw [mul_add,mul_add,← intensity_eq hs]
    apply add_le_add
    · rw [← mul_assoc,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left (hc hi) (by positivity : 0 ≤ 1+ε)]
    apply le_of_eq
    field_simp
  have ha : 1/ε ≤ |location n σ i| := by linarith only [hi]
  have hb : 1/ε ≤ |location n σ (i+1)| := by
    have ht := abs_sub_abs_le_abs_sub (location n σ i) (location n σ (i+1))
    rw [abs_sub_comm,location_add,Nat.cast_one,one_mul,add_sub_cancel_left,abs_of_pos hm] at ht
    rw [location_add,Nat.cast_one,one_mul]
    linarith only [ht,hh,hi]
  rw [cut_zero he hb,cut_zero he ha,sub_self,zero_pow (by decide),mul_zero]
  have hp := slope_pos hs
  have hx : 0 ≤ Coherent.edge n i := sqrt_nonneg _
  positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
