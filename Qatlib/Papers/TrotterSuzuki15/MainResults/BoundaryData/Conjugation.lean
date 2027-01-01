/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Matched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real polynomial Hamiltonians and physical complex conjugation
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


namespace Cayley
local notation "H₁" => Hilbert 1
variable {u v w : H₁} {G F : Gate H₁}
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
open scoped ComplexConjugate


/-- Physical complex conjugation in L² reverses the pairing. -/
theorem mirror_inner (u v : H₁) : inner ℂ (star u) (star v) = inner ℂ v u := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u,Lp.coeFn_star v] with x hx hy
  rw [hx,hy]
  change inner ℂ (conj (u x)) (conj (v x)) = inner ℂ (v x) (u x)
  rw [RCLike.inner_apply,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

/-- Conjugation on the dense physical domain. -/
def mirror (f : Wave 1) : Wave 1 := f.raw.postcompCLM Complex.conjCLE.toContinuousLinearMap

/-- Pointwise value of the conjugated wave. -/
theorem mirror_eval (f : Wave 1) (x : Configuration 1) : mirror f x = conj (f x) := rfl

/-- Complex conjugation is an involution on that domain. -/
theorem mirror_twice (f : Wave 1) : mirror (mirror f) = f := by
  apply Wave.ext
  intro x
  rw [mirror_eval,mirror_eval,starRingEnd_self_apply]

/-- Conjugating before or after passing to physical L² agrees. -/
theorem mirror_inclusion (f : Wave 1) : star (inclusion 1 f) = inclusion 1 (mirror f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (inclusion 1 f),inclusion_ae f,inclusion_ae (mirror f)] with x h h₁ h₂
  rw [h,h₂]
  change conj (inclusion 1 f x) = mirror f x
  rw [h₁,mirror_eval]

/-- Real spatial differentiation commutes with complex
conjugation on the smooth domain. -/
theorem mirror_derivative (f : Wave 1) : D₁ (mirror f) = mirror (D₁ f) := by
  apply Wave.ext
  intro x
  exact (line_derivative 0 (mirror f) x).unique
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      (line_derivative 0 f x))

/-- The physical oscillator generator on smooth functions is
the stated ordinary second-order differential expression. -/
theorem differential (q : ℕ) (f : Wave 1) (x : Configuration 1) :
    (generators q).sum f x =
      (-Complex.I/2) * (-(D₁ (D₁ f) x) + (x 0:ℂ)^q*f x) := by
  have hh : (P₁^2) f = -D₁ (D₁ f) := by
    rw [pow_two,Module.End.mul_apply,momentum,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul,← mul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  rw [sum_generators,LinearMap.smul_apply,LinearMap.add_apply,hh,
    Coupled.Schrodinger.complex_eval]
  change (-Complex.I/2) * (-(D₁ (D₁ f) x) + (X₁^q) f x) = _
  rw [Anharmonic.position_power]

/-- The skew direction changes sign under conjugation for
every real monomial potential. -/
theorem mirror_direction (q : ℕ) (f : Wave 1) :
    mirror ((generators q).sum f) = -(generators q).sum (mirror f) := by
  apply Wave.ext
  intro x
  change mirror _ x = -((generators q).sum (mirror f) x)
  rw [mirror_eval,differential,differential,mirror_derivative,mirror_derivative,mirror_eval,
    mirror_eval,map_mul,map_div₀,map_neg,Complex.conj_I,map_ofNat,map_add,map_neg,map_mul,
    map_pow,Complex.conj_ofReal]
  ring

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
