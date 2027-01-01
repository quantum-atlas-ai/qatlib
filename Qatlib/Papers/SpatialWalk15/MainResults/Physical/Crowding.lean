/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Population
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree intervals chosen after observing the sample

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

/-- No diameter-b degree cluster occupies a fraction a of the vertices,
including clusters selected as a function of the entire graph. -/
def Dispersed (G : SimpleGraph V) (a b : ℝ) :=
  ∀ P : V → Prop, (∀ i j, P i → P j → |valence G i-valence G j| ≤ b) →
    tally P < a*Fintype.card V

/-- Only a small proportion of marks can lie in any single such
interval, uniformly over its center. -/
theorem FrequencyTest.crowding (h : FrequencyTest (Fintype.card V) m p t)
    (hn : 0 < Fintype.card V) (hb : (m:ℝ)*t*b ≤ 1/2) (ha : 0 < a) :
    chance p {G : SimpleGraph V | ¬ Dispersed G a b} ≤
      (1/(Fintype.card V:ℝ) + 20/m)/a^2 := by
  have ht : ∀ G : SimpleGraph V, ¬ Dispersed G a b →
      (a*(Fintype.card V:ℝ))^2 ≤ pairs G b := by
    intro G hG
    unfold Dispersed at hG
    push Not at hG
    obtain ⟨P,hp,hv⟩ := hG
    exact (pow_le_pow_left₀ (by positivity) hv 2).trans (tally_pairs hp)
  apply le_of_mul_le_mul_left _ (show 0 < (a*(Fintype.card V:ℝ))^2 by positivity)
  refine (markov p _ (fun G => pairs G b)
    (fun _ => Finset.sum_nonneg fun _ _ => tally_nonneg _) ht).trans ?_
  refine (h.expected_pairs hb).trans_eq ?_
  field_simp

/-- For any family of bad events indexed by a vertex, a uniform
marginal bound controls the exceptional fraction. Independence of the
bad events for different vertices is not required. -/
theorem few_exceptions (hn : 0 < Fintype.card V) (ha : 0 < a)
    (P : SimpleGraph V → V → Prop) (h : ∀ i, chance p {G | P G i} ≤ b) :
    chance p {G | ¬ tally (P G) < a*Fintype.card V} ≤ b/a := by
  apply le_of_mul_le_mul_left _ (show 0 < a*(Fintype.card V:ℝ) by positivity)
  refine (markov p _ (fun G => tally (P G)) (fun _ => tally_nonneg _)
    (fun _ hh => le_of_not_gt hh)).trans ?_
  rw [mean_tally]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
