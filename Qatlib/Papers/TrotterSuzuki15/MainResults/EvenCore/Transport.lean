/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Existence
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every physical realization commutes with the bounded approximants
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}


/-- A weak Hamiltonian pair determines the inverse of the
shift applied to the sum of the two vectors. -/
theorem inverse_pair {u w : Hilbert 1}
    (h : ∀ v : Wave 1, inner ℂ w (inclusion 1 v) =
      inner ℂ u (inclusion 1 (energyOp d v))) :
    inverseShift d (u+w) = u := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply norm_from_dense (range_dense d) le_rfl
  intro v
  rw [inner_sub_left,inverse_symmetric,inverse_range,inner_add_left,h,rangeMap,
    LinearMap.comp_apply,shiftedWave,LinearMap.add_apply,Module.End.one_apply,map_add,
    inner_add_right,sub_self,norm_zero,zero_mul]

/-- Any physical realization commutes with the inverse on the
original shifted range. Only the generator relation on Schwartz
inputs and unitarity are used. -/
theorem target_range (h : Solves (generators (2*d)).sum U)
    (t : ℝ) (v : Wave 1) :
    inverseShift d (U t (rangeMap d v)) = U t (inverseShift d (rangeMap d v)) := by
  have hd := energy_chain h v t 0
  simp only [pow_zero,Module.End.one_apply] at hd
  rw [inverse_range,rangeMap,LinearMap.comp_apply,shiftedWave,LinearMap.add_apply,
    Module.End.one_apply,map_add,map_add]
  exact inverse_pair (image_pair h hd)

/-- Density extends commutation with the bounded inverse to
the entire Hilbert space. -/
theorem target_inverse (h : Solves (generators (2*d)).sum U)
    (t : ℝ) (v : Hilbert 1) : inverseShift d (U t v) = U t (inverseShift d v) := by
  refine (range_dense d).induction_on (p := fun w =>
    inverseShift d (U t w) = U t (inverseShift d w)) v ?_ (target_range h t)
  exact isClosed_eq ((inverseShift d).continuous.comp (U t).continuous)
    ((U t).continuous.comp (inverseShift d).continuous)

/-- Every physical candidate therefore commutes with each
bounded approximating generator. -/
theorem target_commutes (h : Solves (generators (2*d)).sum U)
    (n : ℕ) (t : ℝ) (v : Hilbert 1) :
    (approximation d n).gen (U t v) = U t ((approximation d n).gen v) := by
  apply speed_commutes
  intro w
  rw [residual,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
    target_inverse h,map_sub]

/-- At any time the derivative on a domain vector is the
transported initial derivative. -/
theorem target_velocity (h : Solves (generators (2*d)).sum U)
    (v : Wave 1) (t : ℝ) :
    HasDerivAt (fun u => U u (inclusion 1 v)) (U t (inclusion 1 ((generators (2*d)).sum v))) t := by
  let L := ((U t).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt _ (h.2.2 v)
  change HasDerivAt (fun s => U t (U s (inclusion 1 v)))
    (U t (inclusion 1 ((generators (2*d)).sum v))) 0 at hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [← h.2.1,zero_add,add_zero] using hd

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
