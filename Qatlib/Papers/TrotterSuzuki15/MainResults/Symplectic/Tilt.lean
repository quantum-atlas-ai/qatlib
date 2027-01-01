/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Rotor
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Inputs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two almost cancelling directions with a fixed sum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- Normalized Schwartz input, independent of the decomposition. -/
def state : Wave 2 := ‖radial‖⁻¹ • radial

/-- The radial packet has strictly positive L² norm. -/
theorem positive : 0 < ‖radial‖ := by
  apply norm_pos_iff.mpr
  intro hz
  exact cross_nonzero (by rw [hz,map_zero])

/-- The state is normalized in its inherited Hilbert-space norm. -/
theorem normalized : ‖state‖ = 1 := by
  rw [state,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ positive.ne']

/-- The normalized packet is fixed infinitesimally by the
angular term. -/
theorem angular_state : angular state = 0 := by
  rw [state,← Complex.coe_smul,map_smul,angular_zero,smul_zero]

/-- The target acts nontrivially on the same normalized packet. -/
theorem cross_state : cross state ≠ 0 := by
  rw [state,← Complex.coe_smul,map_smul]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero positive.ne')) cross_nonzero

/-- The two active directions, each itself a combination of
quadratic monomials. Their coefficients can grow without bound. -/
def pair (s : ℝ) : List (Operator (Wave 2)) :=
  [s⁻¹ • angular, cross - s⁻¹ • angular]

/-- Cancellation leaves the same physical Hamiltonian for every
parameter, independently of the changing pulse directions. -/
theorem sum_pair (s : ℝ) : (pair s).sum = cross := by
  simp [pair]

/-- Both directions are physical homogeneous real quadratics. -/
theorem pair_mem (s : ℝ) : ∀ X ∈ pair s, X ∈ algebra 2 := by
  have hm := (algebra 2).smul_mem s⁻¹ angular_mem
  intro X hx
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact hm
  exact (algebra 2).sub_mem cross_mem hm

/-- Conjugating the angular direction by an actual shear yields
the affine line containing every second direction after scaling. -/
theorem conjugated {g : Flow (Wave 2)} (hg : g.gen = shear) (s : ℝ) :
    conjugate g s angular = angular + s • -cross := by
  have h : ad g.gen angular = -cross := by rw [hg,angular_bracket]
  have hz : ad g.gen (ad g.gen angular) = 0 := by
    rw [h,map_neg,hg,shear_cross,neg_zero]
  rw [affine ((physical_family 2).skew _ angular_mem) hz,h]

/-- Every second direction fixes the slightly sheared packet
infinitesimally. No restriction on its eventual pulse time enters. -/
theorem tilted_zero {g : Flow (Wave 2)} (hg : g.gen = shear)
    {s : ℝ} (hs : 0 < s) :
    (cross - s⁻¹ • angular) (g.act s state) = 0 := by
  have hz := carry g s angular state
  rw [angular_state,map_zero,conjugated hg] at hz
  have he : cross - s⁻¹ • angular = -(s⁻¹ • (angular + s • -cross)) := by
    rw [smul_add,inv_smul_smul₀ hs.ne']
    abel
  rw [he,LinearMap.neg_apply,LinearMap.smul_apply,← hz,smul_zero,neg_zero]

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
