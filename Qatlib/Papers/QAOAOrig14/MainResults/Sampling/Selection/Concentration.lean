/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Empirical
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian

@[expose] public section

/-!
# Simultaneous accuracy for all rows of an actual sweep

Each row has its own Born law. The one-row Chebyshev estimate uses the
range of the clause count. A finite union bound under the joint table
law then permits the winning row to depend on every measurement.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {V I : Type} [Fintype I] {p N r : ℕ}
variable (C : Clauses V I)

variable {X : Type} [Fintype X]

/-- Mass of an event under the specified finite probability law. -/
def chance (d : FinDist X) (E : X → Prop) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter E, d.prob x

/-- The event mass also equals the expected indicator. -/
theorem chance_eq (d : FinDist X) (E : X → Prop) [DecidablePred E] :
    chance d E = d.expect (fun x => if E x then 1 else 0) := by
  classical
  unfold chance expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> simp [h]

/-- A deterministic implication from simultaneous row success implies a
joint probability guarantee for any finite list of row failure events. -/
theorem chance_joint {J : Type} [Fintype J] (d : FinDist X)
    (bad : J → X → Prop) (E : X → Prop) (h : ∀ x, (∀ i, ¬bad i x) → E x) :
    1 - ∑ i, chance d (bad i) ≤ chance d E := by
  classical
  have hcomp : chance d E + chance d (fun x => ¬E x) = 1 := by
    unfold chance
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← d.sum_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : E x <;> simp [hx]
  have hf : chance d (fun x => ¬E x) ≤ ∑ i, chance d (bad i) := by
    refine le_trans ?_ (fintype_union_bound_mass d.prob d.nonneg bad)
    unfold chance
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      have hne := ((@Finset.mem_filter X (fun y => ¬E y)
        (fun y => Classical.propDecidable (¬E y)) Finset.univ x).mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra! hall
        exact hne (h x hall)⟩
    · exact fun x _ _ => d.nonneg x
  linarith only [hcomp,hf]

variable [DecidableEq V] [Fintype V]

/-- Every single-shot cost lies between zero and m, so its variance is
bounded by m² without knowing the chosen angles. -/
theorem shot_variance (β γ : Fin p → ℝ) :
    (law C β γ).variance C.cost ≤ (Fintype.card I : ℝ)^2 := by
  rw [FinDist.variance_eq_expect_sq_sub]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (C.cost_range x).1 (C.cost_range x).2 2) ((law C β γ).nonneg x)
  rw [← Finset.sum_mul,(law C β γ).sum_one,one_mul] at h
  exact h

/-- The deviation event for an individual row, measured under the joint table law. -/
theorem row_tail (i : Row p N) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    chance (sweep C p N r)
      (fun ω => δ < |avg C.cost (ω i) - objective C (setting i)|) ≤
      (Fintype.card I : ℝ)^2 / (r * δ^2) := by
  have h := (law C (setting i).1 (setting i).2).chebyshev_avg C.cost hr δ hδ
  rw [law_mean,← row_event] at h
  rw [chance_eq]
  exact h.trans (div_le_div_of_nonneg_right (shot_variance C _ _) (by positivity))

/-- A table event implied by simultaneous accuracy loses at most the sum
of the individual row failure bounds. -/
theorem simultaneous (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (E : Data V p N r → Prop)
    (h : ∀ ω, (∀ i, |avg C.cost (ω i) - objective C (setting i)| ≤ δ) → E ω) :
    1 - ((N+1 : ℕ) : ℝ)^(2*p) * ((Fintype.card I : ℝ)^2 / (r*δ^2)) ≤
      chance (sweep C p N r) E := by
  let bad := fun i (ω : Data V p N r) => δ < |avg C.cost (ω i) - objective C (setting i)|
  have hbad : ∀ ω, (∀ i, ¬bad i ω) → E ω :=
    fun ω hω => h ω (fun i => le_of_not_gt (hω i))
  refine le_trans ?_ (chance_joint (sweep C p N r) bad E hbad)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_tail C (N := N) (p := p) i hr hδ)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Row p N) = (N+1)^(2*p) from (Fintype.card_fin _).trans grid_count,
    Nat.cast_pow] at hu
  exact sub_le_sub_left hu _

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
