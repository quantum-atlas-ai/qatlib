/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.CoefficientData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessary coefficient tests for the stronger remainder in Eq. (47)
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
variable {D : Grid}
variable {l o : ℕ}

private theorem size_powers (n : ℕ) :
    ((n:ℝ)^(1/3:ℝ))^2 = (n:ℝ)^(2/3:ℝ) ∧ ((n:ℝ)^(1/3:ℝ))^3 = n := by
  constructor
  · rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)]

private theorem scaled_term {A B C G t : ℝ} (hp : 0 < t)
    (h : |G-A/t-B/t^2| ≤ C/t^3) : |t^2*G-t*A-B| ≤ C/t := by
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,abs_of_nonneg (sq_nonneg t)] at ht
  rwa [show t^2*(G-A/t-B/t^2) = t^2*G-t*A-B by field_simp,
    show t^2*(C/t^3) = C/t by field_simp] at ht

/-- The prediction with inverse-size remainder forces the first coefficient
to be the scalar variational minimum and fixes a second independent limit.
This implication makes no claim that the sharper remainder is attained. -/
theorem necessary {A B C : ℝ} (h : ∀ᶠ n : ℕ in atTop,
    |bushGap n-A/(n:ℝ)^(1/3:ℝ)-B/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) :
    A = leading ∧ Tendsto (fun n : ℕ =>
      (n:ℝ)^(2/3:ℝ)*bushGap n-(n:ℝ)^(1/3:ℝ)*A) atTop (𝓝 B) := by
  let T := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  let S := fun n : ℕ => (n:ℝ)^(2/3:ℝ)*bushGap n-T n*A
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto S atTop (𝓝 B) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (tendsto_const_nhds (x := C) |>.div_atTop ht)
    filter_upwards [h,eventually_gt_atTop 0] with n hn hp
    obtain ⟨ha,hb⟩ := size_powers n
    have hh : |bushGap n-A/T n-B/(T n)^2| ≤ C/(T n)^3 := by
      unfold T;rw [ha,hb];exact hn
    rw [Real.dist_eq]
    dsimp only [S,T]
    rw [← ha]
    exact scaled_term (by positivity) hh
  refine ⟨?_,hv⟩
  have hh := (hv.div_atTop ht).add_const A
  rw [zero_add] at hh
  apply tendsto_nhds_unique _ coefficient
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change S n/T n+A = T n*bushGap n
  have hp : 0 < T n := by unfold T;positivity
  rw [show S n = (T n)^2*bushGap n-T n*A by unfold S T;rw [(size_powers n).1]]
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
