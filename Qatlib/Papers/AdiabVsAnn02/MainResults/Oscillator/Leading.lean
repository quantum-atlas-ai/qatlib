/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Global
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact first term of the critical bush gap in the paper's size variable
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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Replacing the total size by the number of leaves has limiting factor one. -/
theorem change_size :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*core n) atTop (𝓝 1) := by
  have hh := (unit_zero.pow 3).const_sub 1
  rw [zero_pow (by decide),sub_zero] at hh
  have hv := hh.rpow_const (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ (1/3:ℝ))
  rw [one_rpow] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  have hn := size_pos n
  have he : core n^3 = 1/N n := (eq_div_iff hn.ne').mpr
    (by linarith only [core_cube n])
  have ht : 1-core n^3 = (n:ℝ)*(1/N n) := by
    rw [he,N]
    field_simp
    ring
  change (1-core n^3)^(1/3:ℝ) = (n:ℝ)^(1/3:ℝ)*core n
  rw [ht,mul_rpow (Nat.cast_nonneg _) (one_div_pos.mpr hn).le,core]
  norm_num

/-- Return a convergent gap in oscillator units to the original size variable. -/
theorem ordinary (hh : Tendsto (fun n => S n/core n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*S n) atTop (𝓝 a) := by
  have he := change_size.mul hh
  rw [one_mul] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  exact show (n:ℝ)^(1/3:ℝ)*core n*(S n/core n) = _ by
    rw [mul_assoc,mul_div_cancel₀ _ (core_pos _).ne']

/-- The exact leading coefficient at fixed critical time. -/
theorem split_coefficient :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*bushGapAt n critical) atTop (𝓝 (splitting 0)) :=
  ordinary fixed_split

/-- The leading coefficient for the minimum along the entire closed path,
without selecting a fixed parameter in advance. -/
theorem coefficient :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*bushGap n) atTop (𝓝 leading) :=
  ordinary minimum_limit

/-- The first-term equivalent in Eq. (47), with its coefficient specified by
a positive scalar variational minimum. -/
theorem equivalent :
    Asymptotics.IsEquivalent atTop bushGap (fun n : ℕ => leading/(n:ℝ)^(1/3:ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have he := coefficient.div_const leading
  rw [div_self leading_pos.ne'] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change (n:ℝ)^(1/3:ℝ)*bushGap n/leading = bushGap n/(leading/(n:ℝ)^(1/3:ℝ))
  rw [div_div_eq_mul_div,mul_comm]

/-- The ratio between the fixed-time gap and the minimum has a limit.
No identity of the two leading coefficients is assumed. -/
theorem ratio :
    Tendsto (fun n : ℕ => bushGapAt n critical/bushGap n)
      atTop (𝓝 (splitting 0/leading)) := by
  refine (fixed_split.div minimum_limit leading_pos.ne').congr' (Eventually.of_forall fun n => ?_)
  exact div_div_div_cancel_right₀ (core_pos n).ne' _ _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
