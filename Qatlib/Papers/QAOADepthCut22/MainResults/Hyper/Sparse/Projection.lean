/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Measured
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Volumes

@[expose] public section

/-!
# Observed strings and their joint exterior marginals

A fixed subset of the input wires carries the classical assignments.
It is unchanged throughout the interpolation. All auxiliary outcomes
are summed out, including placeholders used for discarded terms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Circuit Regular

namespace Kit

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}
variable (K : Kit V E W F k D p) (H : E → Finset V) (J : E → Bool)
variable (β γ : Fin p → ℝ)
variable {X : Type} [Fintype X] [DecidableEq X] (ι : X ↪ V)

/-- The observed string consists exactly of the selected original bits. -/
def observe (x : W → Bool) := x ∘ (ι.trans K.sites)

/-- Probability of a particular observed string. -/
def output (y : X → Bool) :=
  ∑ x with K.observe ι x = y, K.law H J β γ x

omit [DecidableEq X] in
/-- Marginalizing over auxiliary measurement records preserves nonnegativity. -/
theorem output_nonneg (y : X → Bool) : 0 ≤ K.output H J β γ ι y :=
  Finset.sum_nonneg fun x _ => probability_nonneg _ _ _ x

/-- Total probability of the measured assignment. -/
theorem output_total : ∑ y, K.output H J β γ ι y = 1 := by
  unfold output
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  exact probability_total _ _ _

omit [DecidableEq X] in
/-- Event probabilities are sums over all records with the given restriction. -/
theorem event (S : Finset (X → Bool)) :
    ∑ y ∈ S, K.output H J β γ ι y =
      ∑ x with K.observe ι x ∈ S, K.law H J β γ x :=
  Finset.sum_fiberwise_eq_sum_filter _ _ _ _

/-- Original sites whose measured marginals might change. -/
def exposed (S : Finset W) := Finset.univ.filter fun i => K.sites (ι i) ∈ S

omit [Fintype W] [DecidableEq X] in
/-- Only original sites enter the overlap count. -/
theorem exposed_card (S : Finset W) : (K.exposed ι S).card ≤ S.card := by
  have hs : (K.exposed ι S).map (ι.trans K.sites) ⊆ S := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    exact (Finset.mem_filter.mp hv).2
  simpa only [Finset.card_map] using Finset.card_le_card hs

omit [DecidableEq X] in
/-- Entire exterior marginals agree on consecutive graphs. -/
theorem exterior (A : E → Finset V) (B : E → Bool) (G : Finset F)
    (h : edited (K.graph H) (K.graph A) (K.signs J) (K.signs B) G)
    (S : Finset (X → Bool))
    (hs : ∀ x y, (∀ v ∉ K.exposed ι (affected (K.graph H) (K.graph A) p G), y v = x v) →
      (y ∈ S ↔ x ∈ S)) :
    ∑ y ∈ S, K.output H J β γ ι y = ∑ y ∈ S, K.output A B β γ ι y := by
  rw [K.event,K.event]
  apply exterior_mass β γ D _ _ _ _ G h
  intro x y hxy
  have he : K.observe ι y ∈ S ↔ K.observe ι x ∈ S := hs _ _ fun v hv =>
    hxy _ fun hw => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,he]

end Kit

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
