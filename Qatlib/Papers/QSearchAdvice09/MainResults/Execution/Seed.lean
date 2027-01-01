/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Angle
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.Theorem13CorrectedHami
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A block-local preparation with exact known success amplitude

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}
variable (e : Layout n d)

/-- Place the active block at response one. Store the unused weight at
the fixed inactive coordinate of any chosen address. -/
def seed (S : Finset (Fin n)) (y : Fin n) : QState (Fin d) :=
  fun i => if i ∈ S.image (slot e) then (amplitude S.card : ℂ)
    else if i=dark e y then (Real.sqrt (1-(S.card:ℝ)*amplitude S.card^2) : ℂ) else 0

/-- The active and inactive masses add to one. -/
theorem seed_mass (S : Finset (Fin n)) (y : Fin n) :
    ∑ i, ‖seed e S y i‖^2 = 1 := by
  have hd : dark e y ∉ S.image (slot e) := by
    intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    exact dark_ne e y x hx.symm
  have he (i) : ‖seed e S y i‖^2 =
      (if i ∈ S.image (slot e) then amplitude S.card^2 else 0) +
        if i=dark e y then 1-(S.card:ℝ)*amplitude S.card^2 else 0 := by
    by_cases h : i=dark e y
    · subst i
      simp [seed,hd,Real.sq_sqrt (sub_nonneg.mpr (fits S.card))]
    by_cases hi : i ∈ S.image (slot e) <;> simp [seed,hi,h,Real.norm_eq_abs]
  simp only [he,sum_add_distrib]
  rw [← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,
      card_image_of_injective _ (slot_injective e),nsmul_eq_mul,sum_ite_eq']
  simp

/-- Every active position starts with the specified amplitude or zero,
independently of the inactive location. -/
theorem seed_slot (S : Finset (Fin n)) (y x : Fin n) :
    seed e S y (slot e x) = if x ∈ S then (amplitude S.card : ℂ) else 0 := by
  have h : slot e x ∈ S.image (slot e) ↔ x ∈ S := by
    constructor
    · intro hi
      obtain ⟨j,hj,hx⟩ := mem_image.mp hi
      rwa [← slot_injective e hx]
    exact fun hx => mem_image_of_mem _ hx
  simp [seed,h,Ne.symm (dark_ne e y x)]

/-- Preparation depends on the block, never on the marked location.
All these unitaries are free in the known-advice query model. -/
theorem loader (S : Finset (Fin n)) (z : Fin d) :
    ∃ A : Operator d, A ∈ unitaryGroup (Fin d) ℂ ∧
      preparedAAState A z = seed e S (e z).1.1 := by
  obtain ⟨A,ha,he⟩ := Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn z
    (seed e S (e z).1.1) (seed_mass e S _)
  refine ⟨A,ha,?_⟩
  ext i
  rw [preparedAAState,applyGate_eq_mulVec_ket,he]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
