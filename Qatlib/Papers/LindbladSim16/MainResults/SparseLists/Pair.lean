/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Permutation
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact equal-weight unitary pairs for complex partial matchings

Two phases centered on the desired direction interpolate its magnitude.
The auxiliary edges added by the permutation completion cancel exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

private theorem phasor {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) :
    ∃ u : Bool → ℂ, (∀ b, ‖u b‖ = 1) ∧ u true + u false = 2*(r:ℂ) := by
  let z : ℂ := ⟨r,Real.sqrt (1-r^2)⟩
  have hz : ‖z‖ = 1 := by
    have hu : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ h h')
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (r*r+Real.sqrt (1-r^2)*Real.sqrt (1-r^2)) = 1
    rw [Real.mul_self_sqrt hu,←sq,add_sub_cancel,Real.sqrt_one]
  refine ⟨fun b => if b then z else star z,?_,?_⟩
  · intro b
    cases b <;> simp [hz]
  · apply Complex.ext <;> simp [z]; ring

/-- Two phases with a prescribed sum throughout the closed disk. -/
theorem two_phases {z : ℂ} (hg : 0 < γ) (hz : ‖z‖ ≤ 2*γ) :
    ∃ u : Bool → ℂ, (∀ b, ‖u b‖ = 1) ∧ (γ:ℂ)*(u true + u false) = z := by
  by_cases h : z = 0
  · exact ⟨fun b => if b then 1 else -1,fun b => by cases b <;> simp,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  obtain ⟨u,hu,he⟩ := phasor (div_nonneg hp.le (by positivity))
    ((div_le_one (by positivity)).mpr hz)
  let v := z/(‖z‖:ℂ)
  have hv : ‖v‖ = 1 := by
    rw [show v = z/(‖z‖:ℂ) from rfl,norm_div,Complex.norm_of_nonneg hp.le,div_self hp.ne']
  refine ⟨fun b => v*u b,fun b => by rw [norm_mul,hv,hu,one_mul],?_⟩
  rw [←mul_add,he]
  unfold v
  push_cast
  have h₁ : (γ:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h₂ : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- Each complex one-sparse matrix is the scaled sum of two one-sparse
unitaries when each entry is at most twice the common coefficient. -/
theorem paired (hs : Sparse 1 A) (hg : 0 < γ) (hb : ∀ i j, ‖A i j‖ ≤ 2*γ) :
    ∃ U : Bool → Operator D, (∀ b, U b ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U b)) ∧
      ∑ b, (γ:ℂ) • U b = A := by
  obtain ⟨e,he⟩ := completion hs
  choose p hp hq using fun i => two_phases hg (hb i (e i))
  refine ⟨fun b => matrix e (fun i => p i b),
    fun b => ⟨matrix_unitary e _ (fun i => hp i b),matrix_sparse _ _⟩,?_⟩
  ext i j
  rw [Fintype.sum_bool]
  by_cases h : e i = j
  · subst j
    simpa only [matrix,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      ite_true,mul_add] using hq i
  · have hz : A i j = 0 := Classical.byContradiction fun h' => h (he i j h')
    simp [matrix,h,hz]

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
