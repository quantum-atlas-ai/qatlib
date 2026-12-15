/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.LearningGraphs.FlowComplexity.CertificateFlows
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Learning-graph flows as dual adversary certificates

Each arc contributes a real Gram matrix with one feature per assignment of the coordinates
already loaded. For opposite-output inputs only the first-disagreement cut contributes.
The diagonal objective is exactly the maximum of the negative cost and worst positive energy
when both outputs occur. This formalizes the SDP construction in [Belovs2012], Theorem 5.
The construction concerns the nonadaptive learning-graph model and ends at SDP feasibility.
See [the preprint](https://arxiv.org/abs/1205.1534v2).
-/

set_option autoImplicit false

namespace Qatlib.Concepts.LearningGraphs.FlowComplexity

open scoped Matrix
open Classical in
/-- Feasibility in the real dual adversary SDP for a promised Boolean-valued function. -/
def DualAdversaryFeasible {X K A : Type*} [Fintype X] [Fintype K]
    (input : X → K → A) (f : X → Bool) (Z : K → Matrix X X ℝ) (cost : ℝ) : Prop :=
  (∀ i, (Z i).PosSemidef) ∧
  (∀ x y, f x ≠ f y → (∑ i, if input x i ≠ input y i then Z i x y else 0) = 1) ∧
  ∀ x, ∑ i, Z i x x ≤ cost

variable {X K A V E : Type*} [Fintype E] [DecidableEq K]
variable (G : LearningGraph K V E) (input : X → K → A) (f : X → Bool)
variable (p : (x : {x // f x = true}) → CertificateFlow G input f x.1)

/-- An arc's feature amplitude is scaled flow on positive inputs and square-root weight
on negative inputs. -/
noncomputable def arcAmplitude (e : E) (x : X) : ℝ :=
  if hx : f x = true then (p ⟨x, hx⟩).mass e / Real.sqrt (G.weight e)
  else Real.sqrt (G.weight e)

/-- The inner product of arc features is zero across distinct tail assignments. -/
noncomputable def arcGram (e : E) : Matrix X X ℝ :=
  open Classical in fun x y =>
    if AgreesOn input (G.loaded (G.tail e)) x y then
      arcAmplitude G input f p e x * arcAmplitude G input f p e y
    else 0

/-- Coordinate Gram matrices group the arcs that query that coordinate. -/
noncomputable def queryGram (i : K) : Matrix X X ℝ :=
  ∑ e, if G.query e = i then arcGram G input f p e else 0

/-- Arc features indexed by the possible assignments on the tail give a Gram factorization. -/
theorem arc_gram_pos_semidef [Fintype A] [Finite X] (e : E) :
    (arcGram G input f p e).PosSemidef := by
  classical
  let assignment : X → (↥(G.loaded (G.tail e)) → A) := fun x i => input x i
  let B : Matrix (↥(G.loaded (G.tail e)) → A) X ℝ :=
    fun a x => if assignment x = a then arcAmplitude G input f p e x else 0
  have hB : Bᴴ * B = arcGram G input f p e := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    have hassign : AgreesOn input (G.loaded (G.tail e)) x y ↔ assignment x = assignment y := by
      constructor
      · intro h
        funext i
        exact h i i.property
      · intro h i hi
        exact congrFun h ⟨i, hi⟩
    simp only [arcGram, hassign, B]
    simp_rw [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (assignment x)]
    simp [eq_comm (a := assignment x)]
  rw [← hB]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Each coordinate Gram matrix is positive semidefinite. -/
theorem query_gram_pos_semidef [Fintype A] [Finite X] (i : K) :
    (queryGram G input f p i).PosSemidef := by
  apply Matrix.posSemidef_sum Finset.univ
  intro e _
  split_ifs
  · exact arc_gram_pos_semidef G input f p e
  · exact Matrix.PosSemidef.zero

/-- Summing the coordinate matrices only over differing coordinates selects precisely the
arcs whose loaded coordinate differs. -/
private theorem sum_query_gram [Fintype K] (keep : K → Prop) [DecidablePred keep] (x y : X) :
    (∑ i, if keep i then queryGram G input f p i x y else 0) =
      ∑ e, if keep (G.query e) then arcGram G input f p e x y else 0 := by
  classical
  simp only [queryGram, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply]
  calc
    _ = ∑ i, ∑ e, if G.query e = i then
        (if keep i then arcGram G input f p e x y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : keep i <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp_rw [eq_comm (a := G.query e)]
      rw [Finset.sum_ite_eq' Finset.univ (G.query e)]
      simp

/-- On a positive/negative pair the masked sum equals the unit first-disagreement flux. -/
theorem sum_query_gram_ne_eq_one [Fintype K] [Fintype V] (x y : X)
    (hx : f x = true) (hy : f y = false) :
    (open Classical in ∑ i, if input x i ≠ input y i then queryGram G input f p i x y else 0)
      = 1 := by
  classical
  rw [sum_query_gram G input f p (fun i => input x i ≠ input y i)]
  rw [← (p ⟨x, hx⟩).sum_first_disagreement y hy]
  apply Finset.sum_congr rfl
  intro e _
  have hw := (Real.sqrt_pos.2 (G.weight_pos e)).ne'
  by_cases hq : input x (G.query e) = input y (G.query e)
  · simp [hq]
  · rw [ite_eq_left hq]
    by_cases ha : AgreesOn input (G.loaded (G.tail e)) x y
    · simp [ha, hq, arcGram, arcAmplitude, hx, hy, div_mul_cancel₀ _ hw]
    · simp [ha, arcGram]

/-- The diagonal objective is exactly the corresponding positive energy or negative cost. -/
theorem sum_query_gram_diag [Fintype K] (x : X) :
    (∑ i, queryGram G input f p i x x) =
      if hx : f x = true then G.positiveCost (p ⟨x, hx⟩).mass else G.negativeCost := by
  classical
  have h := sum_query_gram G input f p (fun _ => True) x x
  simp only [ite_true] at h
  rw [h]
  split_ifs with hx
  · unfold LearningGraph.positiveCost
    apply Finset.sum_congr rfl
    intro e _
    simp [arcGram, AgreesOn, arcAmplitude, hx, ← pow_two, div_pow,
      Real.sq_sqrt (G.weight_pos e).le]
  · unfold LearningGraph.negativeCost
    apply Finset.sum_congr rfl
    intro e _
    simp [arcGram, AgreesOn, arcAmplitude, hx, ← pow_two, Real.sq_sqrt (G.weight_pos e).le]

/-- A budget bounding the negative cost and every positive energy bounds the dual objective. -/
theorem query_gram_feasible_of_cost [Fintype K] [Fintype V] [Fintype A] [Fintype X]
    (B : ℝ) (hn : G.negativeCost ≤ B) (hp : ∀ x, G.positiveCost (p x).mass ≤ B) :
    DualAdversaryFeasible input f (queryGram G input f p) B := by
  classical
  refine ⟨query_gram_pos_semidef G input f p, ?_, ?_⟩
  · intro x y hxy
    cases hx : f x <;> cases hy : f y
    · exact (hxy (hx.trans hy.symm)).elim
    · convert sum_query_gram_ne_eq_one G input f p y x hy hx using 1
      apply Finset.sum_congr rfl
      intro i _
      have hsym := (query_gram_pos_semidef G input f p i).isHermitian.apply x y
      simp only [star_trivial] at hsym
      simp [ne_comm (a := input x i), hsym]
    · exact sum_query_gram_ne_eq_one G input f p x y hx hy
    · exact (hxy (hx.trans hy.symm)).elim
  · intro x
    rw [sum_query_gram_diag]
    split_ifs with hx
    · exact hp ⟨x, hx⟩
    · exact hn

/-- The flow Gram construction gives a feasible dual adversary certificate at the
maximum of the negative cost and the worst positive-input energy. -/
theorem query_gram_feasible [Fintype K] [Fintype V] [Fintype A] [Fintype X]
    [Nonempty {x // f x = true}] :
    DualAdversaryFeasible input f (queryGram G input f p)
      (max G.negativeCost (G.worstPositiveCost fun x => (p x).mass)) := by
  refine query_gram_feasible_of_cost G input f p _ (le_max_left _ _) fun x => ?_
  refine le_trans ?_ (le_max_right G.negativeCost (G.worstPositiveCost fun y => (p y).mass))
  exact le_ciSup (Finite.bddAbove_range fun y => G.positiveCost (p y).mass) x

/-- When both output classes occur, the largest diagonal cost is exactly the graph's
max-normalized complexity. -/
theorem query_gram_objective_eq [Fintype K] [Fintype X] [Nonempty X]
    [Nonempty {x // f x = true}] (y : X) (hy : f y = false) :
    (⨆ x, ∑ i, queryGram G input f p i x x) =
      max G.negativeCost (G.worstPositiveCost fun x => (p x).mass) := by
  apply le_antisymm
  · apply ciSup_le
    intro x
    rw [sum_query_gram_diag]
    split_ifs with hx
    · exact (le_ciSup (Finite.bddAbove_range fun y => G.positiveCost (p y).mass) ⟨x, hx⟩).trans
        (le_max_right _ _)
    · exact le_max_left _ _
  · apply max_le
    · have h : _ ≤ ⨆ x, ∑ i, queryGram G input f p i x x :=
        le_ciSup (Finite.bddAbove_range _) y
      simpa [sum_query_gram_diag, hy] using h
    · apply ciSup_le
      intro x
      have h : _ ≤ ⨆ z, ∑ i, queryGram G input f p i z z :=
        le_ciSup (Finite.bddAbove_range _) x.val
      simpa [sum_query_gram_diag, x.property] using h

/-- Balancing the weights supplies a dual witness at the geometric mean of the negative
cost and a positive uniform bound on the flow energies. -/
theorem exists_dual_adversary_feasible_geometric [Fintype K] [Fintype V] [Fintype A] [Fintype X]
    (B : ℝ) (hn : 0 < G.negativeCost) (hB : 0 < B)
    (hp : ∀ x, G.positiveCost (p x).mass ≤ B) :
    ∃ Z, DualAdversaryFeasible input f Z (Real.sqrt (G.negativeCost * B)) := by
  obtain ⟨factor, hf, hneg, hpos⟩ := G.exists_balanced_weights (fun x => (p x).mass) B hn hB hp
  let q := fun x => (p x).scaleWeights factor hf
  exact ⟨queryGram (G.scaleWeights factor hf) input f q,
    query_gram_feasible_of_cost _ input f q _ hneg.le hpos⟩

end Qatlib.Concepts.LearningGraphs.FlowComplexity
