/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Labeling
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.CostLayer

@[expose] public section

/-!
# Transporting ring amplitudes along the cyclic labeling

Use the site bijection of a connected two-regular graph to transport
the entire output vector. This preserves the exact support statement
on the odd boundary, where the edge cones are no longer disjoint.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Matrix SimpleGraph Signal
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

section
variable {W : Type} [Fintype W] [DecidableEq W]
    (e : W ≃ V) {C : (V → Bool) → ℝ} {D : (W → Bool) → ℝ}
    (h : ∀ x, C x = D (x ∘ e))
include h

private theorem step_iso (β γ : ℝ) (x y : V → Bool) :
    step β γ C x y = step β γ D (x ∘ e) (y ∘ e) := by
  rw [step_entry,step_entry,h y]
  congr 1
  exact (e.prod_comp (fun i => q (-β) (x i) (y i))).symm

private theorem circuit_iso (β γ : Fin p → ℝ) (x y : V → Bool) :
    circuit p β γ C x y = circuit p β γ D (x ∘ e) (y ∘ e) := by
  induction p generalizing x y with
  | zero =>
    have he : x ∘ e = y ∘ e ↔ x = y := (e.symm.arrowCongr (Equiv.refl Bool)).injective.eq_iff
    simp [circuit,Matrix.one_apply,he]
  | succ p ih =>
    rw [circuit,circuit,Matrix.mul_apply,Matrix.mul_apply]
    refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
    rw [ih,step_iso e h]
    rfl

/-- Amplitudes agree pointwise whenever the objective is obtained
by permuting the physical wires. -/
theorem state_iso (β γ : Fin p → ℝ) (x : V → Bool) :
    state β γ C x = state β γ D (x ∘ e) := by
  rw [state,state,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_
  rw [circuit_iso e h,plus,plus,Fintype.card_congr e]
  rfl

end

variable {n : ℕ} {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]

/-- The numbered ring and the input graph have the same physical
MaxCut amplitudes in their respective computational bases. -/
theorem cyclic_state (f : (cycleGraph (n+3)).Copy G)
    (hd : G.IsRegularOfDegree 2) (hc : G.Connected) (β γ : Fin p → ℝ) (x : V → Bool) :
    state β γ (cut G.edgeFinset) x = state β γ (plain n) (x ∘ f.toHom) :=
  state_iso (Equiv.ofBijective f.toHom ⟨f.injective,cycle_surjective hd hc f⟩)
    (C := cut G.edgeFinset) (D := plain n) (cyclic_cut f hd hc) β γ x

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
