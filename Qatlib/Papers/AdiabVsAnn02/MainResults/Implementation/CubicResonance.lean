/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unique inverse-size displacement for simultaneous first-order resonance

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

/-- Coefficient of the inverse-size displacement at resonance, in the
physical convention with n bits. -/
def crossing (q : ℕ) (t a b : ℝ) :=
  (orderOne q t a b 0-orderOne q t b a 0)/(Prefactor.drift q b-Prefactor.drift q a)

/-- The denominator cannot vanish at the physical pair of minima. -/
theorem drift_lt (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    Prefactor.drift q (weight θ) < Prefactor.drift q (weight φ) := by
  have hs := Prefactor.spread_pos hw hq
  unfold Prefactor.spread at hs
  linarith only [hs]

/-- Exact conversion of energy mismatch into detuning. -/
theorem mismatch (hd : Prefactor.drift q a < Prefactor.drift q b) (t κ : ℝ) :
    orderOne q t b a κ-orderOne q t a b κ =
      (κ-crossing q t a b)*(Prefactor.drift q b-Prefactor.drift q a) := by
  rw [order_affine q t b a κ,order_affine q t a b κ,crossing,sub_mul,
    div_mul_cancel₀ _ (sub_pos.mpr hd).ne']
  ring

/-- No other shift matches the two first-order energies. -/
theorem resonance_iff (hw : Wells q t θ φ) (hq : 3 ≤ q) (κ : ℝ) :
    orderOne q t (weight θ) (weight φ) κ = orderOne q t (weight φ) (weight θ) κ ↔
      κ = crossing q t (weight θ) (weight φ) := by
  have hd := drift_lt hw hq
  rw [eq_comm,← sub_eq_zero,mismatch hd,mul_eq_zero,or_iff_left (sub_pos.mpr hd).ne',
    sub_eq_zero]

/-- A uniform error in both finite approximations gives a second-order
error in physical time. -/
theorem displacement (hd : Prefactor.drift q a < Prefactor.drift q b)
    (h₁ : |E-h*orderOne q t a b κ| ≤ C*h^2)
    (h₂ : |E-h*orderOne q t b a κ| ≤ C*h^2) :
    |(t+h*κ)-(t+h*crossing q t a b)| ≤
      2*C/(Prefactor.drift q b-Prefactor.drift q a)*h^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hd)]
  rw [show t+h*κ-(t+h*crossing q t a b) = h*(κ-crossing q t a b) by ring,
    ← abs_of_pos (sub_pos.mpr hd),← abs_mul,mul_assoc,← mismatch hd]
  rw [show h*(orderOne q t b a κ-orderOne q t a b κ) =
    E-h*orderOne q t a b κ-(E-h*orderOne q t b a κ) by ring]
  apply (abs_sub _ _).trans
  linarith only [h₁,h₂]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
