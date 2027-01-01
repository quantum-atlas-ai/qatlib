/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Empirical
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Concentration
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.FiniteHoeffding

@[expose] public section

/-!
# Only logarithmically many repetitions in the grid size

Bound the absolute deviation in each row by the bounded-observation
inequality, then use a union bound under the actual sweep law. The true
row means need not agree and the cost range may have width zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {V I : Type} [Fintype I] {p N r : ℕ}
variable (C : Clauses V I)

variable [DecidableEq V] [Fintype V]

/-- A bound for the row deviation event using the physical score distribution,
including the case of a constant score. -/
theorem row_confidence (i : Row p N) (hr : 0 < r) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hsize : (Fintype.card I : ℝ)^2 * Real.log (2/q) ≤ 2*r*δ^2) :
    chance (sweep C p N r)
      (fun ω => δ ≤ |avg C.cost (ω i) - objective C (setting i)|) ≤ q := by
  have h := (law C (setting i).1 (setting i).2).hoeffding_avg_of_samples C.cost
    (fun x _ => C.cost_range x) hr hδ hq (by rwa [sub_zero])
  rw [law_mean,← row_event] at h
  rw [chance_eq]
  exact h

/-- Uniformly good estimates give an angle and a measured string, with
a logarithmic dependence on the number of grid rows and inverse failure rate. -/
theorem confidence (p : ℕ) {ε δ s : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 0 < s) (hN : 0 < N) (hr : 0 < r)
    (hmesh : scale (Fintype.card I) (Fintype.card V) p / ε ≤ N)
    (hsize : (Fintype.card I : ℝ)^2 * Real.log (2*s*((N+1 : ℕ) : ℝ)^(2*p)) ≤ 2*r*δ^2) :
    1 - 1/s ≤ chance (sweep C p N r)
      (Meets C hr (maximum C p - (ε+2*δ)) (maximum C p - (ε+δ))) := by
  let G : ℝ := ((N+1 : ℕ) : ℝ)^(2*p)
  have hG : 0 < G := by unfold G; positivity
  let bad := fun i (ω : Data V p N r) => δ ≤ |avg C.cost (ω i) - objective C (setting i)|
  have hsum (i : Row p N) : chance (sweep C p N r) (bad i) ≤ 1/(s*G) := by
    apply row_confidence C i hr hδ (by positivity)
    rw [div_div_eq_mul_div,div_one,← mul_assoc]
    exact hsize
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsum i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Row p N) = (N+1)^(2*p) from (Fintype.card_fin _).trans grid_count,
    Nat.cast_pow] at hu
  have hq : ∑ i, chance (sweep C p N r) (bad i) ≤ 1/s :=
    hu.trans (le_of_eq (show G * (1/(s*G)) = 1/s by field_simp))
  refine (sub_le_sub_left hq 1).trans (chance_joint _ bad _ ?_)
  intro ω h
  exact select_on_accurate C hε hN hr hmesh ω (fun i => (lt_of_not_ge (h i)).le)

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
