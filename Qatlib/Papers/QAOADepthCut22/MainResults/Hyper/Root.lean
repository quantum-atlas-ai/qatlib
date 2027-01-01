/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Iteration
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed root readout after all contractions

Summing the remaining paths gives Eq. (8.16) for arbitrary signs.
All other sites of the ambient hypergraph are still present but
their free path weights sum to one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {p : ℕ}
variable {H : E → Finset V} (J : E → Bool) (r : E) {k : ℕ}
variable (β γ : Fin p → ℝ) (D : ℕ)

/-- Summing exactly the root sites produces the central signed sum
on q = k+1 paths. -/
theorem root_sum (u : Fin (k+1) ≃ H r) (z : V → Bits p) :
    ∑ b : Paths p (k+1), (∏ i, f β (b i)) *
      partialValue H J r k β γ D 0 p (put u z b) =
      central k β γ D (J r) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  have ha : angle H γ r (put u z b) = phase γ b := by
    simp only [angle,parity_put,phase]
  rw [partialValue,retained,root_front,edges,Finset.prod_singleton,observed,parity_put,
    edgePhase,ha,enumerate_prod u,weight,Finset.prod_mul_distrib]
  simp only [put_at]
  ring

variable [Fintype V]

/-- There is no factor of the Hilbert space dimension from sites
outside the retained subgraph. -/
theorem root_value (hu : uniform H k) :
    integral β (partialValue H J r k β γ D 0 p) = central k β γ D (J r) := by
  let u := enumerate (hu r)
  rw [← resample u β]
  simp_rw [root_sum J r β γ D u]
  exact integral_const _ _

variable [NeZero k] {D}

/-- The path sum on the retained edges is independent of all signs.
Only the overall observable sign remains in the one-edge formula. -/
theorem retained_sum (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p) :
    integral β (retained H J γ D r (edges H r p)) = central k β γ D (J r) := by
  have h : retained H J γ D r (edges H r p) =
      partialValue H J r k β γ D p 0 := by
    funext z
    simp [partialValue,message]
  rw [h,peel_all J r β γ 0 hu hd hg le_rfl,zero_add,root_value J r β γ D hu]

/-- Eq. (8.8) from the signed hyperedge path sum before contraction. -/
theorem retained_value (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p) :
    (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) *
      integral β (retained H J γ D r (edges H r p)) =
      finiteValue k β γ D := by
  rw [retained_sum J r β γ hu hd hg,central_value]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
