/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.SquareIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The boundary current of the oscillatory wave
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


variable {f g : ℝ → ℂ}

/-- Boundary form in the reflected coordinate. -/
def current (f g : ℝ → ℂ) (s : ℝ) :=
  conj (deriv f s)*g s - conj (f s)*deriv g s

/-- The derivative of the boundary form is the skew part of
the pairing with the formal Hamiltonian. -/
theorem current_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (q : ℕ) (x : ℝ) :
    HasDerivAt (current f g)
      (inner ℂ (f x) (image q g x) - inner ℂ (image q f x) (g x)) x := by
  have hf₁ := ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
  have hg₁ := ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
  have hf₂ := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1 x).hasDerivAt
  have hg₂ := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).1 x).hasDerivAt
  have hi {u : ℝ → ℂ} {v : ℂ} (h : HasDerivAt u v x) :
      HasDerivAt (fun y => conj (u y)) (conj v) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  have hh := ((hi hf₂).mul hg₁).sub ((hi hf₁).mul hg₂)
  convert hh using 1 <;> try rfl
  rw [image,image,RCLike.inner_apply,RCLike.inner_apply,map_sub,map_neg,map_mul,
    map_pow,Complex.conj_ofReal]
  ring

/-- The outgoing current in the tail has a constant nonzero
value, independent of the degree. -/
theorem carrier_current (ha : 0 < a) (hs : 0 < s) :
    current (carrier a) (carrier a) s = -2*Complex.I := by
  have hp : (s^(2*a):ℝ) * (s^(-a))^2 = (1:ℝ) := by
    rw [sq,← Real.rpow_add hs,← Real.rpow_add hs,show 2*a+(-a+-a) = 0 by ring,Real.rpow_zero]
  have hc : ((s^(2*a):ℝ):ℂ) * (conj (carrier a s) * carrier a s) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,amplitude a hs,
      ← Complex.ofReal_mul,hp,Complex.ofReal_one]
  have hd : conj (slope a s) - slope a s = -2*Complex.I*((s^(2*a):ℝ):ℂ) := by
    rw [slope,map_add,map_mul,map_neg,map_inv₀,map_mul,Complex.conj_I,
      Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_ofReal]
    ring
  rw [current,(carrier_deriv ha hs).deriv,map_mul]
  calc
    _ = (conj (slope a s) - slope a s)*(conj (carrier a s)*carrier a s) := by ring
    _ = _ := by rw [hd,mul_assoc,hc,mul_one]

/-- The smooth truncation near the origin does not change
the nonzero current limit at infinity. -/
theorem outgoing_current (ha : 0 < a) :
    Tendsto (current (outgoing a) (outgoing a)) atTop (𝓝 (-2*Complex.I)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with x hx
  have hh := outgoing_tail a hx
  rw [current,hh.eq_of_nhds,hh.deriv.eq_of_nhds,← current,carrier_current ha (by linarith)]

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
