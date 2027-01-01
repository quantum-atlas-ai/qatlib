/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Flip
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Support
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.SupportTree

@[expose] public section

/-!
# Reversing a clause outside the edge cone

The modified cost adds one parity term. Its phase cancels out of
the Heisenberg observable at every step for which both endpoints
are outside the current support.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [Fintype V] [DecidableEq V] {x y u v : V} {p : ℕ}

private theorem drop_phase (C : (V → Bool) → ℝ) (γ : ℝ) {S : Finset V}
    {A : Matrix (V → Bool) (V → Bool) ℂ} (h : ActsOn S A) (hx : x ∉ S) (hy : y ∉ S) :
    pull (evolve γ (driver ((fun z => parity z s(x,y)) + C))) A =
      pull (evolve γ (driver C)) A := by
  let F (z : V → Bool) := parity z s(x,y)
  have he : driver (F + C) = driver F + driver C := by
    ext a b
    by_cases hab : a = b <;> simp [driver,hab]
  have hm : Commute A (driver F) := by
    unfold F
    rw [parity_driver]
    exact (h x hx).2.symm.mul_right (h y hy).2.symm
  have hc : Commute (driver F) (driver C) := diagonal_comm _ _
  rw [he,evolve_add γ hc,pull_mul,
    pull_fixed (evolve_unitary γ (driver_hermitian F))
      ((hm.smul_right Complex.I).smul_right (-γ)).exp_right]

variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    (a : G.Adj u v) (b : G.Adj x y)
include a b

/-- The original and modified circuits give identical pulled-back
root observables whenever the reversed edge is absent from the cone. -/
theorem outside_pull (β γ : Fin p → ℝ) (ho : s(x,y) ∉ treeEdges G p u v) :
    pull (circuit p β γ ((fun z => parity z s(x,y)) + cut G.edgeFinset))
      (bitZ u * bitZ v) =
    pull (circuit p β γ (cut G.edgeFinset)) (bitZ u * bitZ v) := by
  induction p with
  | zero => rfl
  | succ k ih =>
    have hx : x ∉ sitesAt G k u v := fun h => ho (incident h b)
    have hy : y ∉ sitesAt G k u v := fun h => ho (Sym2.eq_swap ▸ incident h b.symm)
    have hs : ActsOn (sitesAt G k u v)
        (pull (circuit k (fun i => β i.succ) (fun i => γ i.succ) (cut G.edgeFinset))
          (bitZ u * bitZ v)) := by
      rw [Graph.rescale_all]
      exact (edge_cone 1 _ _ a).2
    rw [circuit,circuit,pull_mul,pull_mul,ih _ _ (fun h => ho (treeEdges_step k a h)),
      step,step,pull_mul,pull_mul,mix_trim _ hs]
    exact drop_phase _ _ ((mix_support _ _).pull hs) hx hy

/-- The equality transfers to the actual initial state and Born mean. -/
theorem outside_parity (β γ : Fin p → ℝ) (ho : s(x,y) ∉ treeEdges G p u v) :
    observe ((fun z => parity z s(x,y)) + cut G.edgeFinset) β γ (fun z => parity z s(u,v)) =
      observe (cut G.edgeFinset) β γ (fun z => parity z s(u,v)) := by
  have read (C : (V → Bool) → ℝ) :
      (observe C β γ (fun z => parity z s(u,v)) : ℂ) =
        star (plus V) ⬝ᵥ (pull (circuit p β γ C) (bitZ u * bitZ v) *ᵥ plus V) := by
    rw [← parity_driver,pull,driver,← heisenberg,expectation_born]
    simp only [observe,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Complex.ofReal_inj.mp
  rw [read,read,outside_pull a b β γ ho]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
