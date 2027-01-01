/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Products indexed by ordered sequences of unordered edges

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Number of times a given edge occurs in a word. -/
def timesUsed {E : Type} [DecidableEq E] (f : ι → E) (e : E) :=
  (Finset.univ.filter fun i => f i = e).card

/-- Every position contributes once to the total multiplicity. -/
theorem total_times {E : Type} [Fintype E] [DecidableEq E] (f : ι → E) :
    ∑ e, timesUsed f e = Fintype.card ι := by
  unfold timesUsed
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- The possible edges used by a word are precisely the nonzero counts. -/
theorem positive_times {E : Type} [DecidableEq E] (f : ι → E) (e : E) :
    0 < timesUsed f e ↔ e ∈ Finset.univ.image f := by
  simp [timesUsed,Finset.card_pos,Finset.Nonempty]

/-- Regroup a word by edge, keeping each multiplicity. -/
theorem regroup {E : Type} [Fintype E] [DecidableEq E] (f : ι → E) (g : E → ℝ) :
    ∏ i, g (f i) = ∏ e, g e ^ timesUsed f e := by
  rw [← Finset.prod_fiberwise Finset.univ f (fun i => g (f i))]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [timesUsed,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => congrArg g (Finset.mem_filter.mp hi).2

/-- Exact expectation of a word in edge fluctuations. In particular,
any edge used just once makes the entire expectation vanish. -/
theorem mean_word (p : unitInterval) (f : ι → EdgeIndex V) :
    mean p (fun G => ∏ i, fluctuation p (bits G (f i))) =
      ∏ e, moment p (timesUsed f e) := by
  have h : ∀ G : SimpleGraph V, (∏ i, fluctuation p (bits G (f i))) =
      ∏ e, fluctuation p (bits G e) ^ timesUsed f e :=
    fun G => regroup f (fun e => fluctuation p (bits G e))
  simp_rw [h]
  exact independent_edges p (fun e b => fluctuation p b ^ timesUsed f e)

/-- Sum of multiplicities in the exponent and number of distinct edges
in the extra factor. -/
theorem count_weights {E : Type} [Fintype E] [DecidableEq E] (f : ι → E) (x z : ℝ) :
    (∏ e, (if timesUsed f e = 0 then 1 else z)*x^timesUsed f e) =
      z^(Finset.univ.image f).card * x^Fintype.card ι := by
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,total_times]
  have hw : ∀ e, (if timesUsed f e = 0 then 1 else z) =
      if e ∈ Finset.univ.image f then z else 1 := by
    intro e
    simp only [← positive_times,Nat.pos_iff_ne_zero,ite_not]
  simp_rw [hw]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

/-- A dimension-free factor at each step, plus one extra factor per
distinct edge. No injectivity of the indexing word is assumed. -/
theorem mean_word_le (f : ι → EdgeIndex V) (hz : 0 ≤ z) (hx : 1 ≤ x)
    (hp : (p:ℝ) ≤ z*x^2) :
    |mean p (fun G => ∏ i, fluctuation p (bits G (f i)))| ≤
      z^(Finset.univ.image f).card * x^Fintype.card ι := by
  rw [mean_word,Finset.abs_prod,← count_weights]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => moment_weight p hz hx hp _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
