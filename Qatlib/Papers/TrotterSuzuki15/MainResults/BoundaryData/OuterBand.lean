/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.MeasuredCost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The nonzero outer band of coordinate powers in the Hermite basis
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


/-- The first nonzero Hermite coefficient of a nonzero smooth
wave is at a specified index. -/
def First (n : ℕ) (f : Wave 1) := High n f ∧ inner ℂ (mode n) f ≠ 0

/-- Each normalized Hermite function starts at its own level. -/
theorem first_mode (n : ℕ) : First n (mode n) := by
  refine ⟨fun j hj => orthonormal_mode.2 (ne_of_lt hj),?_⟩
  rw [inner_self_eq_norm_sq_to_K,(number_mode n).1]
  simp

/-- Lowering a non-vacuum mode produces a multiple of its
immediate predecessor. -/
theorem previous (n : ℕ) : ∃ c : ℂ, down (mode (n+1)) = c • mode n := by
  rw [mode,unitWave,map_smul,down_up,(number_mode n).2]
  refine ⟨(‖up (mode n)‖:ℂ)⁻¹ * (((2*(n:ℝ)+1:ℝ):ℂ)+1),?_⟩
  rw [mul_smul,add_smul,one_smul]

/-- A wave orthogonal to all lower levels pairs trivially
with the lowered mode. -/
theorem lower_zero (h : High (n+1) f) :
    inner ℂ (down (mode n)) f = 0 := by
  cases n with
  | zero => rw [mode_down,inner_zero_left]
  | succ j =>
    obtain ⟨c,hc⟩ := previous j
    rw [hc,inner_smul_left,h _ (by omega),mul_zero]

/-- Multiplication by the physical coordinate is half the
sum of the two ladder operations. -/
theorem position_split (f : Wave 1) : X₁ f = (2:ℂ)⁻¹ • (up f + down f) := by
  rw [up,down,LinearMap.sub_apply,LinearMap.add_apply]
  module

/-- On a sufficiently high wave the next coefficient in the
position image comes from the raising term on the test side. -/
theorem edge_formula (h : High (n+1) f) :
    inner ℂ (mode n) (X₁ f) =
      (2:ℂ)⁻¹ * ((‖up (mode n)‖:ℂ) * inner ℂ (mode (n+1)) f) := by
  rw [symmetry ((canonical 1).position 0),position_split,inner_smul_left,inner_add_left,
    lower_zero h,add_zero]
  have he := mode_up n
  conv_lhs => rw [he]
  rw [inner_smul_left,Complex.conj_ofReal,map_inv₀,map_ofNat]

/-- A coordinate can move the first nonzero mode down by at
most one. -/
theorem position_high (h : High (n+1) f) : High n (X₁ f) := by
  intro j hj
  rw [edge_formula (fun i hi => h i (by omega)),h _ (by omega),mul_zero,mul_zero]

/-- The lowest permitted coefficient is in fact nonzero. -/
theorem first_position (h : First (n+1) f) : First n (X₁ f) := by
  refine ⟨position_high h.1,?_⟩
  rw [edge_formula h.1]
  have he : mode n ≠ 0 := norm_ne_zero_iff.mp (by rw [(number_mode n).1]; exact one_ne_zero)
  have hp := norm_ne_zero_iff.mpr (up_nonzero he)
  exact mul_ne_zero (inv_ne_zero two_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp) h.2)

/-- The q-th power of position has an exact nonzero outer
diagonal in the complete Hermite basis. -/
theorem position_outer (n q : ℕ) : First n ((X₁^q) (mode (n+q))) := by
  induction q generalizing n with
  | zero => simpa using first_mode n
  | succ q ih =>
    rw [pow_succ',Module.End.mul_apply,show n+(q+1) = (n+1)+q by omega]
    exact first_position (ih _)

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
