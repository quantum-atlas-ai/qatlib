/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NearDegrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting exceptional marks and ordered pairs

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

/-- Number of vertices satisfying a predicate, as a real scalar. -/
def tally (P : V → Prop) := ∑ i, if P i then (1:ℝ) else 0

omit [DecidableEq V] in
/-- A tally is nonnegative. -/
theorem tally_nonneg (P : V → Prop) : 0 ≤ tally P :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [DecidableEq V] in
/-- Agreement with the cardinality of the corresponding set of marks. -/
theorem tally_eq (P : V → Prop) : tally P = (({i | P i} : Set V).ncard:ℝ) := by
  rw [tally,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Fintype.card_subtype,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rfl

omit [DecidableEq V] in
/-- Monotonicity under deterministic implications. -/
theorem tally_mono {P Q : V → Prop} (h : ∀ i, P i → Q i) : tally P ≤ tally Q := by
  rw [tally_eq,tally_eq]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard fun i => h i)

omit [DecidableEq V] in
/-- Counting marks in a union. -/
theorem tally_or (P Q : V → Prop) : tally (fun i => P i ∨ Q i) ≤ tally P + tally Q := by
  unfold tally
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq]

/-- A sum of individual probabilities gives the expected number of marks. -/
theorem mean_tally (p : unitInterval) (P : SimpleGraph V → V → Prop) :
    mean p (fun G => tally (P G)) = ∑ i, chance p {G | P G i} := by
  unfold tally
  rw [mean_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chance_mean]
  rfl

/-- Ordered pairs of vertices with close degrees, including the diagonal. -/
def pairs (G : SimpleGraph V) (b : ℝ) :=
  ∑ i, tally (fun j => |valence G i-valence G j| ≤ b)

omit [DecidableEq V] in
/-- Squaring the number of marks counts ordered pairs. -/
theorem tally_pairs {G : SimpleGraph V} {P : V → Prop}
    (h : ∀ i j, P i → P j → |valence G i-valence G j| ≤ b) :
    tally P ^ 2 ≤ pairs G b := by
  rw [sq,tally,Finset.sum_mul,pairs]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : P i
  · rw [ite_eq_left hi,one_mul]
    exact tally_mono fun j hj => h i j hi hj
  rw [ite_eq_right hi,zero_mul]
  exact tally_nonneg _

/-- Number of candidate pairs in the entire sample. -/
theorem FrequencyTest.expected_pairs (h : FrequencyTest (Fintype.card V) m p t)
    (hb : (m:ℝ)*t*b ≤ 1/2) :
    mean p (fun G : SimpleGraph V => pairs G b) ≤
      (Fintype.card V:ℝ)*(1 + (Fintype.card V:ℝ)*(20/m)) := by
  have hu : ∀ i j : V, chance p {G : SimpleGraph V | |valence G i-valence G j| ≤ b} ≤
      (if i = j then (1:ℝ) else 0) + 20/m := by
    intro i j
    by_cases he : i = j
    · rw [ite_eq_left he]
      have ha : chance p {G : SimpleGraph V | |valence G i-valence G j| ≤ b} ≤
          chance p (Set.univ : Set (SimpleGraph V)) := measureReal_mono (Set.subset_univ _)
      refine ha.trans ?_
      simp only [chance,measureReal_def,measure_univ,ENNReal.toReal_one]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right he,zero_add]
    exact h.near he hb
  unfold pairs
  rw [mean_sum]
  simp_rw [mean_tally]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hu i j).trans_eq ?_
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [mul_add]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
