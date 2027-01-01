/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Symmetric
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Density
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bounded inverse of the positive shift and its complement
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


/-- The map from the Schwartz domain to the physical space
given by one shifted power. -/
def rangeMap (d : ℕ) := (inclusion 1).comp (shiftedWave d)

/-- Density for one positive shift. -/
theorem range_dense (d : ℕ) : DenseRange (rangeMap d) := by
  simpa only [pow_one] using! shifted_dense d 1

/-- The inverse of the positive shift extended to the ambient
Hilbert space by its contraction estimate on the dense range. -/
def inverseShift (d : ℕ) : Hilbert 1 →L[ℂ] Hilbert 1 :=
  (inclusion 1).extendOfNorm (rangeMap d)

/-- The complementary operator is H times the shifted inverse
on the original range. It is bounded on the entire Hilbert space. -/
def residual (d : ℕ) : Hilbert 1 →L[ℂ] Hilbert 1 := 1 - inverseShift d

/-- The extended inverse has the right action on all original
range elements. -/
theorem inverse_range (d : ℕ) (v : Wave 1) :
    inverseShift d (rangeMap d v) = inclusion 1 v := by
  apply LinearMap.extendOfNorm_eq (range_dense d)
  exact ⟨1,fun w => by rw [one_mul];exact (contraction d w).1⟩

/-- On the same inputs the residual returns the unshifted
Hamiltonian action. -/
theorem residual_range (d : ℕ) (v : Wave 1) :
    residual d (rangeMap d v) = inclusion 1 (energyOp d v) := by
  rw [residual,sub_apply,one_apply_eq_self,
    inverse_range,rangeMap,LinearMap.comp_apply,shiftedWave,LinearMap.add_apply,
    Module.End.one_apply,map_add,add_sub_cancel_left]

/-- The inverse is symmetric on the whole physical space. -/
theorem inverse_symmetric (d : ℕ) (v w : Hilbert 1) :
    inner ℂ (inverseShift d v) w = inner ℂ v (inverseShift d w) := by
  refine (range_dense d).induction_on₂ (p := fun a b =>
      inner ℂ (inverseShift d a) b = inner ℂ a (inverseShift d b)) ?_ ?_ v w
  · exact isClosed_eq (((inverseShift d).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((inverseShift d).continuous.comp continuous_snd))
  intro a b
  rw [inverse_range,inverse_range]
  exact (shift_symmetric d a b).symm

/-- The residual is also symmetric. -/
theorem residual_symmetric (d : ℕ) (v w : Hilbert 1) :
    inner ℂ (residual d v) w = inner ℂ v (residual d w) := by
  rw [residual,sub_apply,sub_apply,
    one_apply_eq_self,one_apply_eq_self,
    inner_sub_left,inner_sub_right,inverse_symmetric]

/-- The inverse has dense range because its image contains
all the original Schwartz vectors. -/
theorem inverse_dense (d : ℕ) : DenseRange (inverseShift d) := by
  refine (Coupled.Schrodinger.dense 1).mono ?_
  rintro _ ⟨v,rfl⟩
  exact ⟨_,inverse_range d v⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
