/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Edgeless

@[expose] public section

/-!
# Certain success on an edgeless graph

At walk time π/2, each site flips with amplitude −i. The phase
of the whole register is therefore (−i)^n. Its readout is the
all-ones independent set with probability one, as on page 14.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.Edgeless

open Real
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable (V : Type) [Fintype V]

/-- The final ket at the specified time, including the global phase. -/
theorem state_full (γ : Fin 0 → ℝ) :
    state (⊥ : SimpleGraph V) (fun _ => π/2) γ =
      Pi.single (full V) ((-Complex.I) ^ Fintype.card V) := by
  classical
  funext x
  have he : x = full V ↔ ∀ v, x.bits v = true := by
    refine ⟨?_,fun h => Legal.ext (funext h)⟩
    rintro rfl v
    rfl
  have hq (a : Bool) : q (-(π/2)) a false = if a then -Complex.I else 0 := by
    cases a <;> simp [q]
  rw [kernel,Pi.single_apply]
  simp only [hq,Fintype.prod_ite_zero,Finset.prod_const,Finset.card_univ,he]

/-- The probability distribution is concentrated on the full set. -/
theorem certain (γ : Fin 0 → ℝ) (x : Legal (⊥ : SimpleGraph V)) :
    probability ⊥ (fun _ => π/2) γ x = if x = full V then 1 else 0 := by
  rw [probability,state_full,Pi.single_apply]
  split <;> simp

/-- The expectation equals the total number of vertices. -/
theorem mean_full (γ : Fin 0 → ℝ) :
    mean (⊥ : SimpleGraph V) (fun _ => π/2) γ = Fintype.card V := by
  change ∑ x, probability (⊥ : SimpleGraph V) (fun _ => π/2) γ x * cost ⊥ x = _
  simp [certain,cost_full]

/-- For the edgeless graph the one-walk maximum exists and equals
the combinatorial optimum. -/
theorem attained :
    IsGreatest (values (⊥ : SimpleGraph V) 0) (Fintype.card V) := by
  refine ⟨?_,?_⟩
  · rw [← mean_full V (fun _ => 0)]
    exact mean_mem _ _ _
  rintro _ ⟨b,γ,_,rfl⟩
  exact mean_le _ b γ fun x => (cost_range _ x).2

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.Edgeless
