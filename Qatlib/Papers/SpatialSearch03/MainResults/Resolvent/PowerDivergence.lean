/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PowerAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The exact convergence range and logarithmic divergence of the series in (39)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Above and at the threshold, each doubling of the radius gives another
fixed amount to the partial sums. -/
theorem power_dyadic_lower (hd : 2*p ≤ d) (h : 0 < d) (k : ℕ) :
    (k:ℝ) * ((4*(d:ℝ))^p)⁻¹ ≤ ∑ m ∈ integerCube d (2^k), frequencyPower p m := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun _ _ => frequencyPower_nonneg _ _
  | succ k ih =>
    have ha := power_annulus_lower hd h (r:=2^k) (by positivity)
    rw [sum_sdiff_eq_sub (integerCube_mono (show 2^k ≤ 2*2^k by omega))] at ha
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    linarith

/-- At d = 2p, the growth is also bounded above by a linear function
of the logarithm of the cube side. -/
theorem power_dyadic_upper (hd : d = 2*p) (k : ℕ) :
    ∑ m ∈ integerCube d (2^k), frequencyPower p m ≤
      (∑ m ∈ integerCube d 1, frequencyPower p m) + k * (5:ℝ)^d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := power_annulus_upper hd (r:=2^k) (by positivity)
    rw [sum_sdiff_eq_sub (integerCube_mono (show 2^k ≤ 2*2^k by omega))] at ha
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    linarith

/-- For positive dimension the sum in (39) converges exactly when d < 2p. -/
theorem frequencyPower_summable_iff (h : 0 < d) :
    Summable (frequencyPower (d:=d) p) ↔ d < 2*p := by
  refine ⟨fun hs => ?_,frequencyPower_summable⟩
  by_contra! hd
  have hg : 0 < ((4*(d:ℝ))^p)⁻¹ := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((∑' m : Frequency d, frequencyPower p m) /
    ((4*(d:ℝ))^p)⁻¹)
  have hl := (power_dyadic_lower hd h k).trans (hs.sum_le_tsum _ (fun _ _ => frequencyPower_nonneg _ _))
  exact ((div_lt_iff₀ hg).mp hk).not_ge hl

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
