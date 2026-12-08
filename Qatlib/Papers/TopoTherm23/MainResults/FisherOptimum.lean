/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stationary values of the two-level thermometric Fisher factor

For Eq. (2) of [SrivastavaEtAl2023Topo],
`m = D - 1` counts excited labels and `x = Δ / T` is the gap at fixed
positive temperature in the paper's units. The statements concern the
dimensionless factor before optimizing over the full class of spectra.
-/

set_option autoImplicit false

namespace Qatlib.Papers.TopoTherm23.MainResults

/-- The dimensionless Fisher factor for one ground label and m excited labels. -/
noncomputable def spectralFactor (m x : ℝ) : ℝ :=
  x ^ 2 * (m * Real.exp x) / (m + Real.exp x) ^ 2

/-- Stationary equation for the actual Gibbs Fisher factor in the positive-gap domain. -/
def SpectralStationary : Prop :=
  ∀ (m x : ℝ), 0 < m → 0 < x →
    (deriv (spectralFactor m) x = 0 ↔
      2 < x ∧ Real.exp x * (x - 2) = m * (x + 2))

/-- The exact derivative of the actual spectral factor, before optimizing over gaps. -/
theorem factor_derivative (m x : ℝ) (hm : 0 < m) :
    HasDerivAt (spectralFactor m)
      (x * m * Real.exp x *
        (m * (x + 2) - Real.exp x * (x - 2)) / (m + Real.exp x) ^ 3) x := by
  have hx := (hasDerivAt_id x).pow 2
  have he := (Real.hasDerivAt_exp x).const_mul m
  have hd := ((Real.hasDerivAt_exp x).const_add m).pow 2
  have hpos : 0 < m + Real.exp x := add_pos hm (Real.exp_pos x)
  have hne : (m + Real.exp x) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
  convert (hx.mul he).div hd hne using 1 <;> try rfl
  simp [id]
  field_simp [ne_of_gt hpos]
  ring

/-- With positive degeneracy and gap the stationary equation has denominator x−2. -/
theorem stationary_equation : SpectralStationary := by
  intro m x hm hx
  rw [(factor_derivative m x hm).deriv]
  have he := Real.exp_pos x
  have hscale : x * m * Real.exp x ≠ 0 := ne_of_gt (mul_pos (mul_pos hx hm) he)
  have hden : (m + Real.exp x) ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt (add_pos hm he))
  have hz : (x * m * Real.exp x * (m * (x + 2) - Real.exp x * (x - 2)) /
      (m + Real.exp x) ^ 3 = 0) ↔ m * (x + 2) - Real.exp x * (x - 2) = 0 := by
    rw [div_eq_zero_iff, or_iff_left hden]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hscale,
      fun h => mul_eq_zero.mpr (Or.inr h)⟩
  rw [hz]
  constructor
  · intro h
    have heq : Real.exp x * (x - 2) = m * (x + 2) := by linarith
    refine ⟨?_, heq⟩
    by_contra! hnot
    have hl := mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.2 hnot)
    have hr := mul_pos hm (show 0 < x + 2 by linarith)
    linarith
  · intro h
    linarith [h.2]

/-- The equation printed in the topological thermometry source has no positive stationary point. -/
theorem printed_not_stationary (m x : ℝ) (hm : 0 < m) (hx : 0 < x)
    (hprinted : Real.exp x * (2 - x) = m * (2 + x)) :
    deriv (spectralFactor m) x ≠ 0 := by
  intro hz
  have hc := (stationary_equation m x hm hx).1 hz
  have hleft := mul_neg_of_pos_of_neg (Real.exp_pos x) (sub_neg.2 hc.1)
  have hright := mul_pos hm (show 0 < 2 + x by linarith)
  linarith

end Qatlib.Papers.TopoTherm23.MainResults
