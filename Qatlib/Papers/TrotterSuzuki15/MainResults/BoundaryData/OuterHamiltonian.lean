/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.OuterBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hamiltonian outer band detects the top occupied level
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


namespace Support
open EvenCore.Population
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The kinetic part is the difference between twice the
harmonic energy and the quadratic coordinate potential. -/
theorem kinetic (f : Wave 1) : (P₁^2) f = energyOp 1 f - (X₁^2) f := by
  rw [energyOp,ham,mul_one,pow_two,LinearMap.add_apply]
  simp [pow_two]

/-- The second-order kinetic term cannot reach the outer
diagonal of a coordinate power of degree at least three. -/
theorem kinetic_high (hq : 2 < q) (n : ℕ) :
    High (n+1) ((P₁^2) (mode (n+q))) := by
  have hx := (position_outer (n+q-2) 2).1
  rw [show n+q-2+2 = n+q by omega] at hx
  intro i hi
  rw [kinetic,(number_mode _).2,inner_sub_right,inner_smul_right,
    orthonormal_mode.2 (show i ≠ n+q by omega),hx i (by omega),mul_zero,sub_self]

/-- The complete physical skew generator has a nonzero
outer coefficient and no component below that level. -/
theorem generator_outer (hq : 2 < q) (n : ℕ) :
    First n ((generators q).sum (mode (n+q))) := by
  have he := position_outer n q
  have hk := kinetic_high hq n
  rw [sum_generators,LinearMap.smul_apply,LinearMap.add_apply]
  constructor
  · intro i hi
    rw [inner_smul_right,inner_add_right,hk i (by omega),he.1 i hi,zero_add,mul_zero]
  rw [inner_smul_right,inner_add_right,hk n (by omega),zero_add]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero) he.2

/-- An ambient state is supported below n when it annihilates
the high Schwartz waves. -/
def Below (n : ℕ) (z : Hilbert 1) :=
  ∀ f : Wave 1, High n f → inner ℂ (inclusion 1 f) z = 0

/-- An additional independent high test removes the highest
permitted mode. -/
theorem Below.step (h : Below (n+1) z) (he : First n g)
    (hg : inner ℂ (inclusion 1 g) z = 0) : Below n z := by
  intro f hf
  let c := inner ℂ (mode n) f / inner ℂ (mode n) g
  have hh : High (n+1) (f - c • g) := by
    intro j hj
    rw [inner_sub_right,inner_smul_right]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · rw [hf j hlt,he.1 j hlt,mul_zero,sub_self]
    rw [div_mul_cancel₀ _ he.2,sub_self]
  have hi := h _ hh
  rwa [map_sub,map_smul,inner_sub_left,inner_smul_left,hg,mul_zero,sub_zero] at hi

/-- If all Schwartz tests vanish then the physical state vanishes. -/
theorem Below.zero (h : Below 0 z) : z = 0 := by
  apply norm_le_zero_iff.mp
  refine norm_from_dense (Coupled.Schrodinger.dense 1) le_rfl fun f => ?_
  rw [norm_inner_symm,h f (fun _ hj => by omega),norm_zero,zero_mul]

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
