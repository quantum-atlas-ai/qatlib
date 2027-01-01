/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Contraction
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The p contractions of the signed hypertree

After each expansion is removed, every parent receives a product
of D identical cosine sums, exactly the power in Eq. (8.7).
The resulting sum at radius zero is the q-site readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {p : ℕ}
variable (H : E → Finset V) (J : E → Bool) (r : E) (k : ℕ)
variable (β γ : Fin p → ℝ) (D t m : ℕ)

/-- Retained factors with a message at every newly exposed site. -/
def partialValue (z : V → Bits p) :=
  retained H J γ D r (edges H r t) z * ∏ v ∈ front H r t, message k β γ D m (z v)

variable {H k D t} (hu : uniform H k) (hd : regular H D)
  (hg : largeGirth H p) (ht : t < p)
include hu hg ht

/-- Group the frontier messages by the hyperedge in which each child
appears. No edge or spin factor is counted twice. -/
theorem group_by_edge (z : V → Bits p) :
    partialValue H J r k β γ D (t+1) m z =
      retained H J γ D r (edges H r t) z *
      ∏ e ∈ branches H r t, leaf H J r k β γ D t m e z := by
  rw [partialValue,children_union,Finset.prod_biUnion (children_disjoint hu hg ht)]
  unfold retained leaf
  rw [← Finset.prod_sdiff (edges_mono H r hu t),Finset.prod_mul_distrib]
  unfold branches
  ring

include hd

/-- Each old site on the frontier receives D copies of one cosine
sum, even when the D signs are unrelated. -/
theorem group_by_site (z : V → Bits p) :
    ∏ e ∈ branches H r t, contracted H r k β γ D t m e z =
    ∏ v ∈ front H r t, message k β γ D (m+1) (z v) := by
  rw [layer_union,Finset.prod_biUnion (outward_disjoint hu hg ht)]
  refine Finset.prod_congr rfl fun v hv => ?_
  calc
    _ = ∏ _e ∈ outward H r t v, incoming k β γ D m (z v) := by
      refine Finset.prod_congr rfl fun e he => ?_
      rw [contracted,old_singleton hu hg ht (branch_mem hv he) (Finset.mem_sdiff.mp hv).1
        ((mem_starAt H).mp (Finset.mem_sdiff.mp he).1),Finset.prod_singleton]
    _ = _ := by rw [Finset.prod_const,outward_card hu hg ht hd hv];rfl

variable [Fintype V] [NeZero k]

/-- One complete contraction converts the next outer layer into
one more message iteration. -/
theorem peel :
    integral β (partialValue H J r k β γ D (t+1) m) =
    integral β (partialValue H J r k β γ D t (m+1)) := by
  rw [show partialValue H J r k β γ D (t+1) m = _ from
    funext (group_by_edge J r β γ m hu hg ht)]
  rw [contract_layer J β γ D m hu hg ht]
  simp only [group_by_site r β γ m hu hd hg ht]
  rfl

omit ht in
/-- Remove any number of layers up to the circuit depth. -/
theorem peel_all (h : t ≤ p) :
    integral β (partialValue H J r k β γ D t m) =
    integral β (partialValue H J r k β γ D 0 (m+t)) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [peel J r β γ m hu hd hg h,ih (m+1) (by omega),show m+1+t=m+(t+1) by omega]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
