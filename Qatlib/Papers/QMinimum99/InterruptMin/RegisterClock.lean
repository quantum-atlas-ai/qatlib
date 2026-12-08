/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QMinimum99.InterruptMin.ThresholdRegister
public import Qatlib.Papers.QMinimum99.InterruptMin.OriginalDeadline
public import Qatlib.Papers.QMinimum99.Amplification.SourceRestart
import Mathlib.Tactic

/-!
# The measured threshold procedure at the printed deadline

[DurrHoyer1996], §2 and the first paragraph of §3. The comparison clock uses
log₂ N per initialization and one per Grover iteration, including a final
measurement of the allowed prefix. The one-item instance returns its only index immediately. For N>1 the physical threshold-register rows
determine each retry, interruption, and classical threshold update.
-/

@[expose] public section

namespace Qatlib.Papers.QMinimum99

open Qatlib.Concepts.AmplitudeSearch.InterruptMin Qatlib.Concepts.AmplitudeSearch.Amplification
open scoped Classical BigOperators ENNReal

variable {N : ℕ} {α : Type} [LinearOrder α]

open Qatlib.Concepts.SearchStopping.UnknownCount

/-- First nontrivial attempt token, using joint weights from the compiled
threshold-register execution at every exponential-search stage. -/
noncomputable def heldEscapePMF (T : Fin N → α) (hN : 1 < N) (y : Fin N) (stage : ℕ) :
    PMF (SourceToken N hN stage) := by
  let w := fun (n : ℕ) (x : SourceOutcome N stage n) =>
    heldAttemptRow T y (ExponentialSizes N (advance stage n)) x
  have he : w = sourceRow N (strictMarked T y) stage := by
    funext n x
    exact held_attempt_eq T (by omega) y _ x
  exact escapePMF w (sourceDead N hN stage)
    (he ▸ sourceRow_nonneg N hN (strictMarked T y) stage)
    (he ▸ sourceRow_sum N hN (strictMarked T y) stage)
    (he ▸ sourceDead_half N hN (strictMarked T y) stage)

private theorem held_escape_eq (T : Fin N → α) (hN : 1 < N) (y : Fin N) (stage : ℕ) :
    heldEscapePMF T hN y stage = sourceEscapePMF N hN (strictMarked T y) stage := by
  unfold heldEscapePMF sourceEscapePMF
  dsimp only
  have he : (fun (n : ℕ) (x : SourceOutcome N stage n) =>
      heldAttemptRow T y (ExponentialSizes N (advance stage n)) x) =
      sourceRow N (strictMarked T y) stage := by
    funext n x
    exact held_attempt_eq T (by omega) y _ x
  simp only [he]

/-- A quantum search call with the displayed threshold register. A
completed failure retries, while a timeout actually measures the current
query prefix and returns its index for the outer strict comparison. -/
noncomputable def heldCall (T : Fin N → α) (hN : 1 < N) (y : Fin N) (stage budget : ℕ) :
    PMF (CallResult N) :=
  (heldEscapePMF T hN y stage).bind fun x =>
    if hc : x.2.val.1.val < budget then
      match ho : x.2.val.2 with
      | some i => PMF.pure (i, some (budget-x.2.val.1.val))
      | none =>
        have hj := token_none_pos N hN stage x ho
        heldCall T hN y (advance stage x.1 + 1) (budget-x.2.val.1.val)
    else
      (heldIndexPMF T (by omega) y x.2.val.1.val budget).bind fun i => PMF.pure (i, none)
termination_by budget

/-- Including all completed, retried and interrupted calls, the canonical
threshold-register readout realizes the source-clock search law. -/
theorem held_call_eq (T : Fin N → α) (hN : 1 < N) (y : Fin N) (stage budget : ℕ) :
    heldCall T hN y stage budget = sourceCallPMF N hN (strictMarked T y) stage budget := by
  induction budget using Nat.strong_induction_on generalizing stage with
  | h b ih =>
    rw [heldCall.eq_def, sourceCallPMF.eq_def, held_escape_eq]
    congr 1
    funext x
    obtain ⟨skip, ⟨⟨j,o⟩,hx⟩⟩ := x
    cases o with
    | some i =>
      split_ifs
      · rfl
      · rw [held_pmf_eq]
    | none =>
      split_ifs with hc
      · change j.val < b at hc
        have hj : 0 < j.val := token_none_pos N hN stage ⟨skip, ⟨(j,none),hx⟩⟩ rfl
        exact ih (b-j.val) (Nat.sub_lt (by omega) hj) (advance stage skip+1)
      · rw [held_pmf_eq]

/-- Outer execution with the source initialization charge, strict
value update, and final first-register measurement at every interruption. -/
noncomputable def heldOuter (T : Fin N → α) (hN : 1 < N) :
    ℕ → ℝ → Fin N → PMF (Fin N)
  | 0, _, y => PMF.pure y
  | fuel+1, remaining, y =>
    if remaining < 0 then PMF.pure y else
      let afterInit := remaining-binaryLog N
      if afterInit < 0 then
        (heldIndexPMF T (by omega) y 0 0).bind fun i => PMF.pure (checkedUpdate T y i)
      else
        let boundary := queryBoundary afterInit
        (heldCall T hN y 0 boundary).bind fun x =>
          let next := checkedUpdate T y x.1
          match x.2 with
          | none => PMF.pure next
          | some r => heldOuter T hN fuel (afterInit-((boundary-r : ℕ) : ℝ)) next

private theorem held_outer_eq (T : Fin N → α) (hN : 1 < N) (fuel : ℕ) (remaining : ℝ)
    (y : Fin N) : heldOuter T hN fuel remaining y = outerPMF T hN fuel remaining y := by
  induction fuel generalizing remaining y with
  | zero => rfl
  | succ fuel ih =>
    rw [heldOuter, outerPMF]
    dsimp only
    split_ifs
    · rfl
    · rw [held_pmf_eq]
    · rw [held_call_eq]
      congr 1
      funext x
      cases x.2 <;> simp only [ih]

/-- Select the initial threshold uniformly and run the actual measured
source-clock minimum-search procedure up to a real cutoff, with a singleton base case. -/
noncomputable def registerMinimum (T : Fin N → α) (hN : 0 < N) (cutoff : ℝ) : PMF (Fin N) :=
  (iterationPMF N hN).bind fun y =>
    if h1 : N = 1 then PMF.pure y else heldOuter T (by omega) (Nat.floor cutoff+1) cutoff y

/-- Equality of the full final-index distributions, including ties,
the explicit one-item base case, and deadlines that interrupt the search. -/
theorem register_minimum_eq (T : Fin N → α) (hN : 0 < N) (cutoff : ℝ) :
    registerMinimum T hN cutoff = sourceInitialPMF T hN cutoff := by
  unfold registerMinimum sourceInitialPMF sourceMinimumPMF
  simp only [held_outer_eq]

/-- The two-register execution achieves the source half-success guarantee
at its printed deadline under its comparison-iteration charging convention. -/
theorem register_deadline_success (T : Fin N → α) (hN : 0 < N) :
    (1/2 : ℝ) ≤ (expectation (registerMinimum T hN (sourceTimeout N))
      (fun i => if ∀ j, T i ≤ T j then 1 else 0)).toReal := by
  rw [register_minimum_eq]
  exact Qatlib.Papers.QMinimum99.InterruptMin.original_deadline_actual_output T hN

/-- The exponential width stays at one on a singleton table. Every sampled
iteration count is therefore zero. -/
theorem singleton_width (k : ℕ) : ExponentialSizes 1 k = 1 := by
  have hw (n : ℕ) : ExponentialWidth 1 n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => norm_num [ExponentialWidth, ih]
  simp [ExponentialSizes, hw]

/-- Any finite number of literal attempts on a one-item input misses the
strict mark and spends zero source-clock time, strictly below the deadline.
The immediate singleton return in the executor supplies the degenerate case. -/
theorem singleton_clock_stalls (T : Fin 1 → α) (attempts : ℕ)
    (draw : (k : ℕ) → Fin (ExponentialSizes 1 k)) :
    strictMarked T 0 = ∅ ∧
      binaryLog 1 + ∑ k ∈ Finset.range attempts, ((draw k).val : ℝ) = 0 ∧
      0 < sourceTimeout 1 := by
  have hz (k : ℕ) : (draw k).val = 0 := by
    have h : (draw k).val < 1 := (draw k).isLt.trans_le (singleton_width k).le
    omega
  refine ⟨?_, ?_, ?_⟩
  · ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [strictMarked, hi]
  · simp [binaryLog, hz]
  · norm_num [sourceTimeout, binaryLog]

open Qatlib.Papers.QMinimum99.Amplification
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-- Comparing two independently initialized register executions with a
single double-timeout execution on the ordered two-entry table gives
a strict reversal of the proposed dominance in the source iteration clock. -/
theorem register_restart_comparison :
    let oneRun := registerMinimum twoTable (by decide) (sourceTimeout 2)
    let twoRuns := sourceCombineRuns twoTable oneRun oneRun
    let longRun := registerMinimum twoTable (by decide) (2*sourceTimeout 2)
    (event twoRuns (fun i => i = 1)).toReal = (1/16 : ℝ) * (1/3 : ℝ)^66 ∧
    (event longRun (fun i => i = 1)).toReal = (1/4 : ℝ) * (1/3 : ℝ)^66 ∧
    (event twoRuns (fun i => i = 1)).toReal < (event longRun (fun i => i = 1)).toReal := by
  dsimp only
  simp only [register_minimum_eq]
  exact ⟨repeat_failure, longer_failure, failure_worse⟩

end Qatlib.Papers.QMinimum99
