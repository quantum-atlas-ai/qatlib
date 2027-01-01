/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact nonzero measurement and the vanishing higher tail
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- On the true orbit each derivative at index at least two acts
by the indicated scalar, with the full, untruncated input. -/
theorem orbit_derivative (s : ℝ) (j : ℕ) :
    (waves (2+j)).gen ((waves 0).act s mixed) =
      ((((if j = 0 then scale else 0 : ℝ) : ℂ))*Complex.I) • ((waves 0).act s mixed) := by
  apply Packet.ext
  intro x
  rw [waves_eval]
  change _ = (((if j = 0 then scale else 0 : ℝ):ℂ)*Complex.I)*((waves 0).act s mixed) x
  by_cases h : mixed x = 0
  · rw [motion,h,mul_zero,mul_zero,mul_zero]
  rw [values_on_support h]

/-- The measured derivative norm is constant over the exact orbit. -/
theorem observed (s : ℝ) (j : ℕ) :
    ‖(waves (2+j)).gen ((waves 0).act s mixed)‖ =
      if j = 0 then scale else 0 := by
  rw [orbit_derivative,norm_smul,LinearIsometryEquiv.norm_map,mixed_norm,mul_one,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg]
  split <;> norm_num [scale]

/-- A concrete repeated translation word at time zero attains the
exact value on the source interval. -/
theorem attained {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (if j = 0 then scale else 0 : ℝ) ∈ values terms (waves 0) mixed t (2+j) := by
  have h : List.replicate (j+1+1) drift ∈ choices terms (2+j) := by
    refine ⟨by rw [List.length_replicate];omega,?_⟩
    intro f hf
    rw [(List.mem_replicate.mp hf).2]
    simp [terms]
  refine mem_iUnion₂.mpr ⟨reversePulse,by simp [terms],
    mem_iUnion₂.mpr ⟨_,h,0,⟨le_rfl,ht⟩,?_⟩⟩
  dsimp only
  rw [drift_word,show j+1+1 = 2+j by omega,observed]

/-- For every nonnegative horizon, the first relevant maximum in
(4) is positive and the higher ones vanish identically. -/
theorem profile {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    maximum terms (waves 0) mixed t (2+j) =
      if j = 0 then scale else 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨attained ht j,?_⟩
  intro z hz
  obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp hz
  obtain ⟨w,⟨hw,ha⟩,s,_,rfl⟩ := mem_iUnion₂.mp hg'
  obtain ⟨a,hb,he⟩ := arbitrary_word g hg w ha (by omega)
  dsimp only
  rw [he,hw,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_eq (observed _ _)

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
