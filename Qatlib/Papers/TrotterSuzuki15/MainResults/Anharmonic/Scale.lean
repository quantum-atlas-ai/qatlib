/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Subdivision
public import Qatlib.Papers.TrotterSuzuki15.MainResults.SourceTermCount.AnharmonicTermCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the cutoff and time exponents of equation (17)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


open SourceTermCount
variable {C a : ℝ}

/-- Fourth-root scale corresponding to a real occupation cutoff. -/
def width (a : ℝ) := a ^ (1/4 : ℝ)

/-- The chosen width dominates one at every positive integral level. -/
theorem width_ge (ha : 1 ≤ a) : 1 ≤ width a := Real.one_le_rpow ha (by norm_num)

/-- Exact conversion between weight and occupation. -/
theorem width_power (ha : 0 ≤ a) (n : ℕ) : width a ^ n = a ^ ((n:ℝ)/4) := by
  calc
    _ = (width a) ^ (n:ℝ) := (Real.rpow_natCast _ _).symm
    _ = _ := by unfold width; rw [← Real.rpow_mul ha]; congr 1; ring

/-- The occupation bound required by the energy tower. -/
theorem width_four (ha : 0 ≤ a) : width a ^ 4 = a := by
  rw [width_power ha]
  norm_num

/-- The cutoff exponent obtained from the step weight and
the rooted accumulation factor in the true physical error. -/
theorem width_factor (k : ℕ) (hq : 2 ≤ q) (ha : 1 ≤ a) :
    width a ^ (q-2) * orderRoot k (width a ^ (2*q)) =
      a ^ ((q:ℝ)/(4*((k+1:ℕ):ℝ)) + (q:ℝ)/4 - 1/2) := by
  have ha₀ := zero_lt_one.trans_le ha
  rw [width_power ha₀.le,width_power ha₀.le,orderRoot,← Real.rpow_mul ha₀.le,
    ← Real.rpow_add ha₀]
  congr 1
  rw [Nat.cast_sub hq]
  push_cast
  field_simp
  ring

/-- The real segment demand equals the printed expression
without the order prefactor, multiplied by the rooted constant.
This is an equality for the actual subdivision rule. -/
theorem demand_width (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C) (ha : 1 ≤ a)
    (ht : 0 ≤ t) (he : 0 < ε) :
    demand q k C (width a) t ε =
      orderRoot k (2*(C+1)) * a ^ ((q:ℝ)/(4*((k+1:ℕ):ℝ))+(q:ℝ)/4-1/2) *
        t ^ (1 + 1/(2*((k+1:ℕ):ℝ))) / ε ^ (1/(2*((k+1:ℕ):ℝ))) := by
  have hw := zero_le_one.trans (width_ge ha)
  rw [demand,← width_factor k hq ha]
  unfold orderRoot
  rw [Real.div_rpow (by positivity) he.le,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) ht,Real.rpow_add_of_nonneg ht (by norm_num) (by positivity),
    Real.rpow_one]
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
