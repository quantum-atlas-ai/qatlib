/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Marked
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The detuned exchange coefficients and their limiting behavior

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

/-- Splitting measured in units of the on-resonance splitting.
Here q is the diagonal difference divided by twice the coupling. -/
def stretch (q : ℝ) := Real.sqrt (1 + q^2)

/-- Suppression of the transition amplitude by detuning. -/
def share (q : ℝ) := (stretch q)⁻¹

/-- The detuned splitting is at least the resonant splitting. -/
theorem stretch_ge (q : ℝ) : 1 ≤ stretch q :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The amplitude coefficient is positive. -/
theorem share_pos (q : ℝ) : 0 < share q :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (stretch_ge q))

/-- The suppression coefficient never exceeds one. -/
theorem share_le (q : ℝ) : share q ≤ 1 := inv_le_one_of_one_le₀ (stretch_ge q)

/-- The coefficients are those of a planar unit vector. -/
theorem share_sq (q : ℝ) : (q*share q)^2 + (share q)^2 = 1 := by
  rw [mul_pow,← add_one_mul,share,stretch,inv_pow,Real.sq_sqrt (by positivity),add_comm]
  exact mul_inv_cancel₀ (by positivity)

/-- The diagonal component has magnitude at most one. -/
theorem diagonal_le (q : ℝ) : |q*share q| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  linarith [share_sq q,sq_nonneg (share q)]

/-- Cancel the splitting factor. -/
theorem stretch_share (q : ℝ) : stretch q * share q = 1 :=
  mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (stretch_ge q)))

/-- The second identity needed for both detuned modes. -/
theorem stretch_value (q : ℝ) : (1+q^2)*share q = stretch q := by
  have e : stretch q ^ 2 = 1 + q^2 := Real.sq_sqrt (by positivity)
  calc
    _ = (stretch q)^2*share q := by rw [e]
    _ = _ := by rw [sq,mul_assoc,stretch_share,mul_one]

/-- Convergence of the transfer factor to unity forces the scaled
detuning to vanish. -/
theorem share_limit {f : ℕ → ℝ} (h : Tendsto (fun m => share (f m)) atTop (𝓝 1)) :
    Tendsto f atTop (𝓝 0) := by
  have hh := (h.inv₀ one_ne_zero).pow 2
  simp only [share,inv_inv,inv_one,one_pow] at hh
  have he := (hh.sub_const 1).sqrt
  simp only [stretch,Real.sq_sqrt (by positivity : 0 ≤ 1+(_ : ℝ)^2),add_sub_cancel_left,
    Real.sqrt_sq_eq_abs,sub_self,Real.sqrt_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs,sub_zero] using he

/-- A vanishing error in an upper bound cannot hide a detuning loss
when the physical probability tends to one. -/
theorem detuning_necessary {f g e : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 1))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ᶠ m in atTop, g m ≤ share (f m) + e m) :
    Tendsto f atTop (𝓝 0) := by
  apply share_limit
  have hl := hg.sub he
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono (fun m h => sub_le_iff_le_add.mpr h)) (Eventually.of_forall (fun m => share_le _))

end Qatlib.Papers.WongMultimark16.Search.Physical
