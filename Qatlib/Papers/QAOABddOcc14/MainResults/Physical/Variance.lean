/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Distance
public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Incidence

@[expose] public section

/-!
# Variance of the measured number of satisfied constraints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical



open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Matrix
open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V J : Type} [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq J]
  (C : Clauses V J)


variable {k d : ℕ} (hk : ∀ i, (C.wires i).card ≤ k) (hd : ∀ v, (incident C v).card ≤ d)

include hk hd in
/-- The variance of a single measured score grows at most linearly in
the number of clauses at fixed arity and degree. -/
theorem variance (β γ : ℝ) :
    (draw C β γ).variance C.cost ≤
      Fintype.card J * (((k*d)^3 : ℕ) : ℝ) := by
  unfold Clauses.cost
  rw [variance_sum_eq_sum_covariance,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (linked C i))
    (fun j _ h => separate C i j β γ (zone_disjoint C i j h))]
  refine (Finset.sum_le_sum (fun j _ => scoreCovariance_le_one (draw C β γ)
    (C.score i) (C.score j) (C.score_range i) (C.score_range j))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast linked_card C hk hd i

variable {n D : ℕ} (A : E3Instance n)

/-- The incident count is preserved when the index set is restricted
to present triples. -/
theorem incident_card (v : Fin n) :
    (incident (clauses A) v).card ≤ (Incidence.through (presentTriples A) v).card := by
  let S := incident (clauses A) v
  rw [← Finset.card_image_of_injective S Subtype.val_injective]
  refine Finset.card_le_card ?_
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩

/-- The single-shot variance, at any fixed choice of signs. The randomness
here is quantum measurement and differs from the variance in (56). -/
theorem shot_variance (hb : A.BoundedOccurrence D) (β γ : ℝ) :
    (draw (clauses A) β γ).variance (clauses A).cost ≤
      A.numEquations * (((3*(D+1))^3 : ℕ) : ℝ) := by
  rw [← count]
  exact variance (clauses A) (fun i => i.val.sites_card.le)
    (fun v => (incident_card A v).trans ((Incidence.bounded_iff A D).mpr hb v)) _ _

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
