/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.LightCone

@[expose] public section

/-!
# Incidence bounds for fixed-depth signed circuits

Each edited clause is counted at its old and its new position.
Intersecting readout balls have centers at most two radii plus
one edge step apart. The bounds also apply in the presence of
cycles and repeated edge labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Circuit

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (H : E → Finset V) (r : E) {k D : ℕ}

/-- Moving from a site to any other site of an incident edge
costs at most one more round of the edge expansion. -/
theorem expand {t : ℕ} {v u : V} (hv : v ∈ vertices H r t)
    (h : together H v u) : u ∈ vertices H r (t+1) := by
  obtain ⟨e,he,hu⟩ := h
  exact (mem_vertices H r).mpr ⟨e,(mem_next H r).mpr ⟨v,hv,he⟩,hu⟩

/-- Trace a path from a site already in a ball to the observable. -/
theorem reaches {t s : ℕ} {v : V} {read : V → Prop} (hv : v ∈ vertices H r t)
    (h : near (together H) read s v) :
    ∃ u ∈ vertices H r (t+s), read u := by
  induction s generalizing t v with
  | zero => exact ⟨v,hv,h⟩
  | succ s ih =>
    rw [near] at h
    rcases h with h|⟨u,ha,hu⟩
    · obtain ⟨u,hm,hr⟩ := ih hv (by cases s <;> simp [near,h])
      exact ⟨u,vertices_mono H r _ hm,hr⟩
    · rw [show t+(s+1)=t+1+s by omega]
      exact ih (expand H r hv ha) hu

/-- All edges with overlapping readout balls lie in the enlarged ball. -/
theorem meeting {s t : ℕ} {e : E} {v : V} (hv : v ∈ vertices H r t)
    (he : v ∈ vertices H e s) : e ∈ edges H r (t+s+1) := by
  induction s generalizing t v with
  | zero =>
    rw [root_vertices] at he
    exact (mem_next H r).mpr ⟨v,hv,he⟩
  | succ s ih =>
    obtain ⟨f,hf,hvf⟩ := (mem_vertices H e).mp he
    obtain ⟨u,hu,huf⟩ := (mem_next H e).mp hf
    rw [show t+(s+1)+1=t+1+s+1 by omega]
    exact ih (expand H r hv ⟨f,hvf,huf⟩) hu

variable {H} (hu : uniform H k) (hd : regular H D)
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
      (fun v _ => (hd v).le)).trans (Nat.mul_le_mul_right _ hv)

/-- Maximum size of a single clause's readout ball. -/
theorem site_volume (t : ℕ) :
    (vertices H r t).card ≤ ((k+1)*(D+1))^t * (k+1) :=
  (Finset.card_biUnion_le_card_mul (edges H r t) H (k+1)
    (fun e _ => (hu e).le)).trans (Nat.mul_le_mul_right _ (edge_volume r hu hd t))

omit hu hd in
/-- Sites reached from the old or the new locations of the edited clauses. -/
def affected (H H' : E → Finset V) (p : ℕ) (C : Finset E) : Finset V :=
  (C.biUnion fun e => vertices H e p) ∪ (C.biUnion fun e => vertices H' e p)

/-- A single bound covers sign changes and arbitrary rewirings. -/
theorem affected_card {H' : E → Finset V} (hu' : uniform H' k)
    (hd' : regular H' D) (p : ℕ) (C : Finset E) :
    (affected H H' p C).card ≤ 2 * (C.card * (((k+1)*(D+1))^p * (k+1))) := by
  rw [affected,two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => site_volume e hu hd p)
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => site_volume e hu' hd' p))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
