/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Saturated
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Reach

@[expose] public section

/-!
# Bounded-degree estimates for cone sizes

The graph in the enlarged circuit may have short boundary degrees.
The incidence count only needs the global maximum degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (H : E → Finset V) (r : E) {k D : ℕ}

variable {H} (hu : uniform H k) (hd : capped H D)
include hu hd

/-- Bound the number of distinct clauses after any number of rounds. -/
theorem edge_volume (t : ℕ) :
    (edges H r t).card ≤ ((k+1)*(D+1))^t := by
  induction t with
  | zero => simp [edges]
  | succ t ih =>
    have hv := (Finset.card_biUnion_le_card_mul (edges H r t) H (k+1)
      (fun e _ => (hu e).le)).trans (Nat.mul_le_mul_right _ ih)
    rw [edges,pow_succ,← mul_assoc]
    exact (Finset.card_biUnion_le_card_mul _ (starAt H) (D+1)
      (fun v _ => hd v)).trans (Nat.mul_le_mul_right _ hv)

/-- Maximum size of a single clause's readout ball. -/
theorem site_volume (t : ℕ) :
    (vertices H r t).card ≤ ((k+1)*(D+1))^t * (k+1) :=
  (Finset.card_biUnion_le_card_mul (edges H r t) H (k+1)
    (fun e _ => (hu e).le)).trans (Nat.mul_le_mul_right _ (edge_volume r hu hd t))

/-- A single bound covers sign changes and arbitrary rewirings. -/
theorem affected_card {H' : E → Finset V} (hu' : uniform H' k)
    (hd' : capped H' D) (p : ℕ) (C : Finset E) :
    (affected H H' p C).card ≤ 2 * (C.card * (((k+1)*(D+1))^p * (k+1))) := by
  rw [affected,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => site_volume e hu hd p)
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => site_volume e hu' hd' p))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
