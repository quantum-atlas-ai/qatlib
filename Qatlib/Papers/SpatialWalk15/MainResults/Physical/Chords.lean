/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EraseLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local-tree estimate under independent edge sampling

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
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}


/-- Finite union bound with the individual site probabilities retained. -/
theorem finite_union {ι : Type} [Fintype ι] (p : unitInterval)
    (A : ι → Set (SimpleGraph V)) :
    chance p {G | ∃ j, G ∈ A j} ≤ ∑ j, chance p (A j) := by
  let f := fun (G : SimpleGraph V) (j : ι) => if G ∈ A j then (1:ℝ) else 0
  have hn (G : SimpleGraph V) (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ f G j := by
    unfold f
    split <;> norm_num
  have hu (G : SimpleGraph V) (h : G ∈ {G | ∃ j, G ∈ A j}) : 1 ≤ ∑ j, f G j := by
    obtain ⟨j,hj⟩ := h
    have he := Finset.single_le_sum (hn G) (Finset.mem_univ j)
    simpa only [f,ite_eq_left hj] using he
  have ht := markov p _ _ (fun G => Finset.sum_nonneg (hn G)) hu
  rw [one_mul,mean_sum] at ht
  simp only [chance_mean p] at *
  exact ht

/-- Under the degree cap the number of exposed pairs can be bounded
before taking expectation, even with adaptive choices of visited sites. -/
theorem exposed_pairs (p : unitInterval) (i : V) (R : ℕ) (d : ℝ) :
    ∑ v, ∑ w, chance p {G : SimpleGraph V |
      Capped G d ∧ reaches G i R v ∧ reaches G i R w} ≤ ((1+d)^R)^2 := by
  simp only [chance_mean]
  simp_rw [← mean_sum]
  refine le_trans (b := mean p (fun _ : SimpleGraph V => ((1+d)^R)^2)) ?_
    (mean_const _ _ _).le
  apply mean_mono
  intro G
  by_cases h : Capped G d
  · simp only [Set.mem_ofPred_eq,h,true_and]
    rw [pairs_inside]
    exact pow_le_pow_left₀ (by positivity) (h.ball_card i R) _
  simpa [h] using sq_nonneg ((1+d)^R)

/-- A bad ball has an edge whose deletion leaves two exposed
endpoints. The cap remains valid in the erased graph. -/
theorem chord_bound (p : unitInterval) (i : V) (R : ℕ) (d : ℝ) :
    (1-(p:ℝ))*chance p {G : SimpleGraph V | Capped G d ∧ chord G i R} ≤
      (p:ℝ)*((1+d)^R)^2 := by
  let A (v w : V) := {G : SimpleGraph V | Capped G d ∧ G.Adj v w ∧
    reaches (erase G v w) i R v ∧ reaches (erase G v w) i R w}
  let B (v w : V) := {G : SimpleGraph V | Capped G d ∧ reaches G i R v ∧ reaches G i R w}
  have he : {G : SimpleGraph V | Capped G d ∧ chord G i R} =
      {G | ∃ v, G ∈ {G | ∃ w, G ∈ A v w}} := by
    ext G
    simp only [chord,A,Set.mem_ofPred_eq]
    aesop
  have ht : chance p {G | ∃ v, G ∈ {G | ∃ w, G ∈ A v w}} ≤
      ∑ v, ∑ w, chance p (A v w) :=
    (finite_union p _).trans (Finset.sum_le_sum fun v _ => finite_union p (A v))
  have hf : ∀ v w, (1-(p:ℝ))*chance p (A v w) ≤ (p:ℝ)*chance p (B v w) := by
    intro v w
    refine erase_probability p v w _ _ ?_
    rintro G ⟨hg,ha,hu⟩
    exact ⟨ha,hg.erase_le v w,hu⟩
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr p.2.2)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exposed_pairs p i R d) p.2.1)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hf v w

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
