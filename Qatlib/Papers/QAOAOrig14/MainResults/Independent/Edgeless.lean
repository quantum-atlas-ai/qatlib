/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Supremum
import Qatlib.Papers.ManyBodySim96.MainResults.LocalEvolution

@[expose] public section

/-!
# The edgeless graph of Section VII

Here every string is legal. Relabel the restricted adjacency
matrix by the full Boolean cube and use the existing exact
product formula for a one-qubit X mixer at every site.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.Edgeless

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve toggle)

variable (V : Type)

/-- Canonical identification with the full bit register. -/
def register : Legal (⊥ : SimpleGraph V) ≃ (V → Bool) where
  toFun := Legal.bits
  invFun x := ⟨x,by simp⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The all-ones string is legal. -/
def full := (register V).symm (fun _ => true)

variable [Fintype V]

/-- The unrestricted register has the full dimension 2^n. -/
theorem size : Fintype.card (Legal (⊥ : SimpleGraph V)) = 2 ^ Fintype.card V := by
  classical
  rw [Fintype.card_congr (register V),Fintype.card_fun,Fintype.card_bool]

/-- Selecting every vertex realizes the full objective. -/
theorem cost_full : cost ⊥ (full V) = Fintype.card V := by
  simp [full,register,cost,support]

variable [DecidableEq V]

private theorem toggle_iff (v : V) (x y : V → Bool) :
    toggle v x = y ↔ (Finset.univ.filter fun u => x u ≠ y u) = {v} := by
  constructor
  · rintro rfl
    ext u
    rw [Finset.mem_filter,Finset.mem_singleton]
    by_cases h : u = v
    · subst u
      cases he : x v <;> simp [toggle,he]
    · simp [toggle,h]
  · intro he
    funext u
    have hu : x u ≠ y u ↔ u = v := by
      simpa using Finset.ext_iff.mp he u
    by_cases h : u = v
    · subst u
      have hx := hu.mpr rfl
      simp [toggle]
      cases hx' : x v <;> cases hy' : y v <;> simp_all
    · simpa [toggle,Function.update_of_ne h] using not_not.mp (mt hu.mp h)

/-- In the full register the legal adjacency matrix is the sum of
the single-site X operators of Eq. (3). -/
theorem reindex_mixer :
    reindex (register V) (register V) (mixer ⊥) = Circuit.mixer V := by
  ext x y
  rw [Circuit.mixer,Matrix.sum_apply]
  let D := Finset.univ.filter fun u => x u ≠ y u
  change (if D.card = 1 then (1:ℂ) else 0) =
    ∑ v, if toggle v x = y then (1:ℂ) else 0
  by_cases h : D.card = 1
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
    rw [ite_eq_left h,Finset.sum_eq_single v]
    · exact (ite_eq_left ((toggle_iff V v x y).mpr hv)).symm
    · intro w _ hw
      rw [ite_eq_right]
      intro he
      exact hw (Finset.singleton_injective (((toggle_iff V w x y).mp he).symm.trans hv))
    · simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun he => h ?_
    exact Finset.card_eq_one.mpr ⟨v,(toggle_iff V v x y).mp he⟩

/-- Reindexing commutes with the actual matrix exponential. -/
theorem reindex_evolve (b : ℝ) :
    reindex (register V) (register V) (evolve b (mixer ⊥)) = evolve b (Circuit.mixer V) := by
  rw [evolve,evolve,← Qatlib.Papers.ManyBodySim96.MainResults.exp_reindex,← reindex_mixer]
  rfl

/-- Amplitude on an arbitrary legal label at one walk time. -/
theorem kernel (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) (x : Legal (⊥ : SimpleGraph V)) :
    state ⊥ b γ x = ∏ v, Definitions.q (-(b 0)) (x.bits v) false := by
  rw [one_walk,start,Matrix.mulVec_single_one]
  have hi := congrArg (fun M : Matrix (V → Bool) (V → Bool) ℂ =>
    M x.bits (fun _ => false)) (reindex_evolve V (b 0))
  exact hi.trans (Circuit.mixer_entry _ _ _)

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.Edgeless
