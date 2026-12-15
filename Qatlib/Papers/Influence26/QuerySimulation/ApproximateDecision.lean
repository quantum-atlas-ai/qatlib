/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.QuerySimulation.Acceptance
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ClassicalQuery

/-! # Approximate uniform-input Boolean decision complexity

[AaronsonAmbainis2014], Corollary 3.4 (Corollary 23 in arXiv:0911.0996v3), rounds a real-valued
acceptance estimator at one half. The quantum computation need only be correct
with probability two thirds on all but an ε fraction of inputs. The additional
exceptional mass δ comes entirely from the acceptance estimator. -/
@[expose] public section
namespace Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.Influence26 (Cube uniformMean)
open Qatlib.Papers.Influence26
open Qatlib.Papers.AADistrib26
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Convert an acceptance-estimation tree to a Boolean oracle decision tree, without new queries. -/
def classifyTree : ResponseTree n Bool → BoolQueryTree (Fin n) Bool
  | .leaf r => .halt (decide ((1:ℝ)/2 ≤ r))
  | .query j branch => .ask j (classifyTree (branch false)) (classifyTree (branch true))

/-- Executing the converted tree reports exactly the thresholded estimator evaluated on that input. -/
theorem classifyTree_run (tree : ResponseTree n Bool) (x : Cube n) :
    (BoolQueryTree.Run x (classifyTree tree)).1 = decide ((1:ℝ)/2 ≤ tree.eval x) := by
  induction tree with
  | leaf r => rfl
  | query j branch ih =>
    cases h : x j <;> simp [classifyTree, BoolQueryTree.Run, ResponseTree.eval, h, ih]

/-- Thresholding the leaves preserves the original worst-case query budget. -/
theorem classifyTree_depth_le (tree : ResponseTree n Bool) :
    (classifyTree tree).MaxQueries ≤ tree.depth := by
  induction tree with
  | leaf r => rfl
  | query j branch ih =>
    change 1 + max _ _ ≤ 1 + Finset.univ.sup (fun b : Bool => (branch b).depth)
    exact Nat.add_le_add_left (max_le ((ih false).trans
      (Finset.le_sup (f := fun b => (branch b).depth) (Finset.mem_univ false)))
      ((ih true).trans (Finset.le_sup (f := fun b => (branch b).depth)
        (Finset.mem_univ true)))) 1

/-- A bounded-error quantum decision guarantee fails at x if the acceptance probability is
farther than 1/3 from the correct Boolean output. -/
def quantumFailure (target : Cube n → Bool) (p : Cube n → ℝ) (x : Cube n) : ℝ :=
  if 1/3 < |p x - (if target x then (1:ℝ) else 0)| then 1 else 0

/-- The per-input indicator that a classical decision tree returns a wrong answer. -/
def decisionFailure (target : Cube n → Bool) (tree : BoolQueryTree (Fin n) Bool)
    (x : Cube n) : ℝ := if (tree.Run x).1 = target x then 0 else 1

/-- Thresholding a 1/10-accurate estimate cannot flip a Boolean label with 1/3 internal error.
The sum of the two exceptional indicators controls the classical error pointwise. -/
theorem rounded_failure_le (target : Cube n → Bool) (p : Cube n → ℝ)
    (tree : ResponseTree n Bool) (x : Cube n) :
    decisionFailure target (classifyTree tree) x ≤
      quantumFailure target p x + loss (1/10) p tree x := by
  classical
  unfold decisionFailure quantumFailure loss
  rw [classifyTree_run]
  by_cases correct : decide ((1:ℝ)/2 ≤ tree.eval x) = target x
  · simp only [ite_eq_left correct]
    split_ifs <;> norm_num
  · simp only [ite_eq_right correct]
    by_cases good : |p x - (if target x then (1:ℝ) else 0)| ≤ 1/3
    · simp only [ite_eq_right (not_lt_of_ge good), zero_add]
      by_cases close : |tree.eval x - p x| ≤ 1/10
      · exfalso
        apply correct
        have he := abs_le.mp close
        cases hx : target x
        · simp [hx] at good
          have hp := (abs_le.mp good).2
          have h : ¬ (1:ℝ)/2 ≤ tree.eval x := by linarith [he.2]
          exact decide_eq_false h
        · simp [hx] at good
          have hp := (abs_le.mp good).1
          have h : (1:ℝ)/2 ≤ tree.eval x := by linarith [he.1]
          exact decide_eq_true h
      · rw [ite_eq_left (lt_of_not_ge close)]
    · simp only [ite_eq_left (lt_of_not_ge good)]
      split_ifs <;> norm_num

/-- Uniform error of the rounded decision tree is at most the sum of the source and estimation
failure masses. No independence of these two events is required. -/
theorem rounded_error_le (target : Cube n → Bool) (p : Cube n → ℝ)
    (tree : ResponseTree n Bool) :
    uniformMean (decisionFailure target (classifyTree tree)) ≤
      uniformMean (quantumFailure target p) + risk (1/10) p tree := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => rounded_failure_le target p tree x)
  have h := div_le_div_of_nonneg_right hs (show 0 ≤ (Fintype.card (Cube n) : ℝ) by positivity)
  simpa only [uniformMean, risk, Finset.sum_add_distrib, add_div] using h

/-- The minimum deterministic worst-case query budget at uniform error at most ε. -/
def approximateDecisionQueries (target : Cube n → Bool) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ tree : BoolQueryTree (Fin n) Bool,
    tree.MaxQueries = k ∧ uniformMean (decisionFailure target tree) ≤ ε}

/-- Reading a list of coordinates yields a tree that applies the target to the completed record. -/
private def completeRecord (target : Cube n → Bool) :
    List (Fin n) → Cube n → BoolQueryTree (Fin n) Bool
  | [], record => .halt (target record)
  | j :: js, record => .ask j (completeRecord target js (Function.update record j false))
      (completeRecord target js (Function.update record j true))

/-- Reading all coordinates on which the current record may disagree suffices to compute the target. -/
private theorem completeRecord_correct (target : Cube n → Bool) (x : Cube n) (js : List (Fin n))
    (record : Cube n) (h : ∀ i, i ∉ js → record i = x i) :
    ((completeRecord target js record).Run x).1 = target x := by
  induction js generalizing record with
  | nil =>
    have he : record = x := funext (fun i => h i (by simp))
    simp [completeRecord, BoolQueryTree.Run, he]
  | cons j js ih =>
    have he : ∀ i, i ∉ js → Function.update record j (x j) i = x i := by
      intro i hi
      by_cases eq : i = j
      · subst i; simp
      · rw [Function.update_of_ne eq]
        exact h i (by simp [eq,hi])
    have step := ih (Function.update record j (x j)) he
    cases hj : x j <;> simpa [completeRecord, BoolQueryTree.Run, hj] using step

/-- The minimum in the definition of approximate decision complexity is attained. -/
theorem approximate_decision_queries_attained (target : Cube n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ tree : BoolQueryTree (Fin n) Bool, tree.MaxQueries = approximateDecisionQueries target ε ∧
      uniformMean (decisionFailure target tree) ≤ ε := by
  classical
  let tree := completeRecord target (Finset.univ : Finset (Fin n)).toList (fun _ => false)
  have exactRun (x : Cube n) : (tree.Run x).1 = target x :=
    completeRecord_correct target x _ _ (fun i hi => False.elim (hi (by simp)))
  have hz (x : Cube n) : decisionFailure target tree x = 0 := by simp [decisionFailure,exactRun]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ t : BoolQueryTree (Fin n) Bool,
    t.MaxQueries = k ∧ uniformMean (decisionFailure target t) ≤ ε})
    ⟨tree.MaxQueries,tree,rfl,by simpa [uniformMean,hz] using hε⟩

/-- Feasibility with a clean finitely dimensional quantum workspace, worst-case budget k,
and internal bounded error on a uniform (1−ε)-fraction of the Boolean inputs. -/
def ApproximateQuantumFeasible (target : Cube n → Bool) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ (W : Type) (hW : Fintype W) (dW : DecidableEq W) (P : @Program n W hW dW),
    QueryCount P.circuit = k ∧ uniformMean (quantumFailure target (@acceptProb n W hW dW P)) ≤ ε

/-- The minimum quantum worst-case query count at the given uniform exception probability. -/
def approximateQuantumQueries (target : Cube n → Bool) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ApproximateQuantumFeasible target ε k}

/-- The exact read-all program witnesses nonemptiness even when the allowed bad fraction is zero. -/
theorem approximateQuantumFeasible_read_all (target : Cube n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ApproximateQuantumFeasible target ε n := by
  obtain ⟨W,hW,dW,P,hqueries,hcorrect⟩ := read_all_feasible target
  let : Fintype W := hW
  let : DecidableEq W := dW
  refine ⟨W,hW,dW,P,hqueries,?_⟩
  have hz (x : Cube n) : quantumFailure target (acceptProb P) x = 0 := by
    simp [quantumFailure, hcorrect x]
  simpa [uniformMean, hz] using hε

/-- A deterministic Boolean tree simulates any feasible quantum program on all but ε+δ of
the uniformly drawn inputs, with the cap obtained from tolerance 1/10 in the source proof. -/
theorem boolean_program_simulation {W : Type} [Fintype W] [DecidableEq W]
    (P : Program n W) (target : Cube n → Bool) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hgood : uniformMean (quantumFailure target (acceptProb P)) ≤ ε) :
    ∃ tree : BoolQueryTree (Fin n) Bool,
      (tree.MaxQueries:ℝ) ≤ (4*(QueryCount P.circuit:ℝ))^8/((1/10:ℝ)^14*δ^8) ∧
      uniformMean (decisionFailure target tree) ≤ ε+δ := by
  cases n with
  | zero =>
    let unique : Cube 0 := fun i => Fin.elim0 i
    let tree : BoolQueryTree (Fin 0) Bool := .halt (target unique)
    have hzero (x : Cube 0) : decisionFailure target tree x = 0 := by
      have hx : x = unique := Subsingleton.elim _ _
      subst x
      simp [decisionFailure, tree, BoolQueryTree.Run]
    refine ⟨tree, ?_, ?_⟩
    · simp only [tree, BoolQueryTree.MaxQueries, Nat.cast_zero]
      positivity
    · simpa [uniformMean,hzero] using add_nonneg hε hδ.le
  | succ m =>
    obtain ⟨t,cap,est⟩ := circuit_acceptance_estimation (n := m+1) W P.circuit (initial P)
      P.accept P.unitary (normalized_ket _) (eps := (1/10:ℝ)) (delta := δ) (by norm_num) hδ
    have hr : risk (1/10) (acceptProb P) t ≤ δ := est
    refine ⟨classifyTree t, ?_, ?_⟩
    · exact (show ((classifyTree t).MaxQueries:ℝ) ≤ (t.depth:ℝ) by
        exact_mod_cast classifyTree_depth_le t).trans cap
    · exact (rounded_error_le target (acceptProb P) t).trans (add_le_add hgood hr)

/-- The distributional Boolean decision query minimum of [AaronsonAmbainis2014], Corollary 3.4, is bounded by
an explicit polynomial in Qε/δ for all positive δ and nonnegative ε. -/
theorem approximate_decision_query_bound (target : Cube n → Bool) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 < δ) :
    (approximateDecisionQueries target (ε+δ):ℝ) ≤
      (4*(approximateQuantumQueries target ε:ℝ))^8 / ((1/10:ℝ)^14 * δ^8) := by
  let q := approximateQuantumQueries target ε
  have feasible : ApproximateQuantumFeasible target ε q :=
    Nat.sInf_mem (s := {k : ℕ | ApproximateQuantumFeasible target ε k})
      ⟨n, approximateQuantumFeasible_read_all target hε⟩
  obtain ⟨W,hW,dW,P,hcost,herr⟩ := feasible
  let : Fintype W := hW
  let : DecidableEq W := dW
  obtain ⟨t,ht,he⟩ := boolean_program_simulation P target hε hδ herr
  have hmin : approximateDecisionQueries target (ε+δ) ≤ t.MaxQueries :=
    Nat.sInf_le (s := {k : ℕ | ∃ u : BoolQueryTree (Fin n) Bool,
      u.MaxQueries = k ∧ uniformMean (decisionFailure target u) ≤ ε+δ}) ⟨t,rfl,he⟩
  exact (show (approximateDecisionQueries target (ε+δ):ℝ) ≤ (t.MaxQueries:ℝ) by
    exact_mod_cast hmin).trans (by simpa only [hcost] using ht)

end
end Qatlib.Papers.Influence26.UniformSimulation
