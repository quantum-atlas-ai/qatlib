/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Pulses
public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three physical pulses for every time inside the open arc
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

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
open EvenCore.Population
open scoped Real
open Coupled

/-- Passing to ordinary L² preserves products on every input,
including those outside the common differential domain. -/
theorem lift_mul (F G : Gate (Wave 1)) (z : Hilbert 1) :
    realize (extend (F*G)) z = realize (extend F) (realize (extend G) z) := by
  have he : extend (F*G) = extend F * extend G := by
    have hh : (fun x => extend (F*G) x) = fun x => (extend F * extend G) x :=
      UniformSpace.Completion.ext (extend (F*G)).continuous
        (extend F * extend G).continuous fun v => by
          rw [LinearIsometryEquiv.coe_mul,Function.comp_apply,extend_coe,extend_coe,extend_coe]
          rfl
    exact LinearIsometryEquiv.ext (congrFun hh)
  rw [he]
  simp only [realize,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.coe_mul,Function.comp_apply]

/-- For |t| < π the exact solution is three physical shears.
Both position kicks have duration sin(t)/(1+cos(t)), and the
kinetic kick has duration sin(t). -/
theorem three (ht : |t| < π) (z : Hilbert 1) :
    evolution 1 t z =
      potentialKick (outer 1 t) (kineticKick (sine 1 t) (potentialKick (outer 1 t) z)) := by
  let g := globalFlow _ _ (pair.solution (by norm_num : (1:ℝ) ≤ 3))
  have hg : Solves (generators (2*1)).sum (fun u => realize (extend (g.act u))) := by
    rw [show 2*1 = (2:ℕ) by decide,← pair_sum]
    exact realize_group g.generated
  rw [EvenCore.agree (solves 1) hg]
  change realize (extend (joined _ t)) z = _
  rw [← rotation pair ht,sector,lift_mul,lift_mul]
  rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
