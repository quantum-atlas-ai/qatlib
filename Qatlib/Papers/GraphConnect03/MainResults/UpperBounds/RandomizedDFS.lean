/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.UpperBounds.DFSAlgorithm
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.FiniteStoppingTail

/-!
# Adaptive depth-first search with bounded-error choices

The stack and visited set evolve by the DFS transition of [DurrMhallaLei2003], Section 3.
The selector is sampled at the state reached on the current branch. The probability of
an incorrect final state is bounded by the sum of the per-search errors without an
independence assumption between different DFS steps.
-/

@[expose] public section

namespace Qatlib.Papers.GraphConnect03.MainResults.UpperBounds

open scoped ENNReal
open Qatlib.Papers.GraphConnect03.MainResults.Defs
open Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-- Probability of a result event under costed binding, with the continuation selected from the
actual output. -/
theorem event_on_bind {A B : Type} (law : CostedLaw A) (next : A → CostedLaw B)
    (P : B → Prop) :
    event (bind law next) (fun out => P out.1) =
      expectation law (fun out => event (next out.1) (fun result => P result.1)) := by
  change event (PMF.bind law fun x => charge x.2 (next x.1)) _ = _
  refine (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_bind_general law
    (fun x => charge x.2 (next x.1)) (fun out => P out.1)).trans ?_
  apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
  intro out
  exact Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_charge_general
    out.2 (next out.1) (fun x => P x.1)

/-- Bounded DFS with a possibly erroneous selector. Each visited stack state determines
the next search law, and an empty stack halts without charging a search. -/
noncomputable def randomizedDFS {n : ℕ}
    (select : DFSState n → CostedLaw (Option (Vertex n))) :
    ℕ → DFSState n → CostedLaw (DFSState n)
  | 0, st => ret st
  | fuel + 1, st =>
    if st.stack = [] then ret st
    else bind (select st) fun v => randomizedDFS select fuel (dfsStep (fun _ => v) st)

/-- A uniform bound on individual searches gives a worst-case query bound on the same DFS run,
including branches with selector errors. -/
theorem randomized_dfs_bounded {n : ℕ}
    (select : DFSState n → CostedLaw (Option (Vertex n))) (queries : ℕ)
    (hcost : ∀ st, st.stack ≠ [] → BoundedBy (select st) queries) :
    ∀ fuel st, BoundedBy (randomizedDFS select fuel st) (fuel * queries) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st
    exact boundedBy_ret st _
  | succ fuel ih =>
    intro st
    rw [randomizedDFS]
    split_ifs with he
    · exact boundedBy_ret st _
    · rw [Nat.succ_mul, Nat.add_comm]
      exact BoundedBy.bind (hcost st he) (fun v => ih (dfsStep (fun _ => v) st))

/-- On an invariant DFS state with sufficient fuel, conditional selector error at most `η`
per nonempty-stack step yields final failure mass at most `fuel * η`. -/
theorem randomized_dfs_failure {n : ℕ} (G : Digraph n) (root : Vertex n)
    (select : DFSState n → CostedLaw (Option (Vertex n))) (η : ℝ≥0∞)
    (herror : ∀ st, st.stack ≠ [] → event (select st)
      (fun out => ¬ StepOk G (fun _ => out.1) st) ≤ η) :
    ∀ fuel st, DFSInv G root st → dfsMeasure st ≤ fuel →
      event (randomizedDFS select fuel st)
        (fun out => ¬ (DFSInv G root out.1 ∧ out.1.stack = [])) ≤ (fuel : ℝ≥0∞) * η := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    have hlen : st.stack.length = 0 := by unfold dfsMeasure at hfuel; omega
    have hs : st.stack = [] := List.length_eq_zero_iff.mp hlen
    rw [randomizedDFS, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_ret_zero _ (by
      dsimp
      exact not_not.mpr ⟨hinv, hs⟩)]
    exact bot_le
  | succ fuel ih =>
    intro st hinv hfuel
    rw [randomizedDFS]
    split_ifs with hs
    · rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_ret_zero _ (by
        dsimp
        exact not_not.mpr ⟨hinv, hs⟩)]
      exact bot_le
    · rw [event_on_bind _ _ (fun s => ¬ (DFSInv G root s ∧ s.stack = [])),
      Nat.cast_succ, add_mul, one_mul]
      have hc (out : Option (Vertex n) × ℕ) :
          event (randomizedDFS select fuel (dfsStep (fun _ => out.1) st))
              (fun z => ¬ (DFSInv G root z.1 ∧ z.1.stack = [])) ≤
            (fuel : ℝ≥0∞) * η + if ¬ StepOk G (fun _ => out.1) st then 1 else 0 := by
        by_cases hok : StepOk G (fun _ => out.1) st
        · rw [ite_eq_right (not_not.mpr hok), add_zero]
          have hm := DFSInv.measure_step (st := st) hok hs
          exact ih _ (hinv.step hok) (by omega)
        · rw [ite_eq_left hok]
          exact (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _).trans
            (le_add_of_nonneg_left bot_le)
      refine (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall hc).trans ?_
      rw [expectation_add, expectation_const]
      have hind :
          expectation (select st)
            (fun out => if ¬ StepOk G (fun _ => out.1) st then 1 else 0) =
          event (select st) (fun out => ¬ StepOk G (fun _ => out.1) st) := by
        rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq]
        apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr
        intro out
        by_cases h : StepOk G (fun _ => out.1) st <;> simp [h]
      rw [hind]
      exact add_le_add_right (herror st hs) _

/-- Algorithm 1 visits exactly the reachable vertices except on an event of mass at most
`2nη`, and executes at most `2nq` queries on every branch of this same run. -/
theorem randomized_dfs_reachability_and_queries {n : ℕ} (G : Digraph n) (root : Vertex n)
    (select : DFSState n → CostedLaw (Option (Vertex n))) (η : ℝ≥0∞) (q : ℕ)
    (herror : ∀ st, st.stack ≠ [] → event (select st)
      (fun out => ¬ StepOk G (fun _ => out.1) st) ≤ η)
    (hcost : ∀ st, st.stack ≠ [] → BoundedBy (select st) q) :
    let run := randomizedDFS select (2 * n) (initState root)
    event run (fun out => ¬ ∀ v, v ∈ out.1.visited ↔ G.Reach root v) ≤
      ((2 * n : ℕ) : ℝ≥0∞) * η ∧ BoundedBy run (2 * n * q) := by
  classical
  have hmeasure : dfsMeasure (initState root) ≤ 2 * n := by
    have hn : 0 < n := Nat.zero_lt_of_lt root.isLt
    simp [dfsMeasure, initState]
    omega
  let run := randomizedDFS select (2 * n) (initState root)
  refine ⟨?_, randomized_dfs_bounded select q hcost _ _⟩
  calc
    _ ≤ event run (fun out => ¬ (DFSInv G root out.1 ∧ out.1.stack = [])) := by
      simp only [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_eq]
      apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_le_of_forall
      intro out
      by_cases h : DFSInv G root out.1 ∧ out.1.stack = []
      · have hr := fun v => mem_visited_iff_reach h.1 h.2 v
        simp [h, hr]
      · simp only [ite_eq_left h]
        split_ifs <;> simp
    _ ≤ _ := randomized_dfs_failure G root select η herror _ _ (DFSInv.init root) hmeasure

end Qatlib.Papers.GraphConnect03.MainResults.UpperBounds
