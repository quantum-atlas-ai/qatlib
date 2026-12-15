/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Probability.Distributions.ProbabilityCore.EmpiricalStats.CohortSummaries
import Mathlib.Data.Finset.Max

/-!
# Finite restart and depth selection at fixed budgets

A restart is selected using its training loss, then the selected run is measured against
the reporting target. The same checkpoint budget and reporting target are used in both
columns of a paired comparison. Depth selection uses an explicit finite tuning cohort;
reporting can use a different cohort. All optimality statements concern the supplied
candidate sets and observed scores.
-/

@[expose] public section

namespace Qatlib.Foundations.ProbabilityCore.EmpiricalStats

open scoped NNReal

variable {α β Instance Start Setting Target : Type*}

/-- The members of the candidate set that minimize the supplied score. -/
def minimizers [LinearOrder β] (candidates : Finset α) (score : α → β) : Finset α :=
  candidates.filter (fun x => ∀ y ∈ candidates, score x ≤ score y)

/-- A candidate minimizes the score precisely when it belongs to the set and beats
or ties every candidate. -/
theorem mem_minimizers [LinearOrder β] {candidates : Finset α} {score : α → β} {x : α} :
    x ∈ minimizers candidates score ↔ x ∈ candidates ∧
      ∀ y ∈ candidates, score x ≤ score y :=
  Finset.mem_filter

/-- Every nonempty finite linearly scored candidate set has a minimizer. -/
theorem minimizers_nonempty [LinearOrder β] {candidates : Finset α}
    (hc : candidates.Nonempty) (score : α → β) : (minimizers candidates score).Nonempty :=
  let ⟨x, hx, hmin⟩ := Finset.exists_min_image candidates score hc
  ⟨x, mem_minimizers.mpr ⟨hx, hmin⟩⟩

/-- Select a minimizing candidate using the least identifier to break ties. -/
def leastMinimizer [LinearOrder α] [LinearOrder β] (candidates : Finset α)
    (hc : candidates.Nonempty) (score : α → β) : α :=
  (minimizers candidates score).min' (minimizers_nonempty hc score)

/-- The selected identifier belongs to the candidates and minimizes their scores. -/
theorem least_minimizer_spec [LinearOrder α] [LinearOrder β] {candidates : Finset α}
    (hc : candidates.Nonempty) (score : α → β) :
    leastMinimizer candidates hc score ∈ candidates ∧
      ∀ y ∈ candidates, score (leastMinimizer candidates hc score) ≤ score y :=
  mem_minimizers.mp (Finset.min'_mem _ _)

/-- The selected identifier is no larger than any other minimizer. -/
theorem least_minimizer_le [LinearOrder α] [LinearOrder β] {candidates : Finset α}
    (hc : candidates.Nonempty) {score : α → β} {x : α}
    (hx : x ∈ minimizers candidates score) : leastMinimizer candidates hc score ≤ x :=
  Finset.min'_le _ _ hx

/-- One run's training loss and reported target-dependent measurements.
The cost column uses the reporting protocol supplied by the caller. -/
structure RunObservation (Target : Type*) where
  /-- The loss used to choose a restart. -/
  trainingLoss : ℝ
  /-- The run's probability for each specified success event. -/
  targetProbability : Target → ℝ≥0
  /-- Every target event has probability at most one. -/
  targetProbability_le_one : ∀ target, targetProbability target ≤ 1
  /-- The observed or derived cost for each specified success event. -/
  targetCost : Target → ℝ≥0

/-- The observation at the prescribed checkpoint from the restart with least training
loss among the supplied starts, using the least start identifier on ties. -/
noncomputable def selectedRun [LinearOrder Start] (starts : Finset Start)
    (hs : starts.Nonempty) (budget : ℕ) (record : Start → ℕ → RunObservation Target) :
    RunObservation Target :=
  record (leastMinimizer starts hs (fun s => (record s budget).trainingLoss)) budget

/-- The returned observation is an actual run at the given checkpoint and its training
loss is at most that of every candidate start at that checkpoint. -/
theorem selected_run_spec [LinearOrder Start] {starts : Finset Start} (hs : starts.Nonempty)
    (budget : ℕ) (record : Start → ℕ → RunObservation Target) :
    ∃ s ∈ starts, selectedRun starts hs budget record = record s budget ∧
      ∀ t ∈ starts, (record s budget).trainingLoss ≤ (record t budget).trainingLoss := by
  have h := least_minimizer_spec hs (fun s => (record s budget).trainingLoss)
  exact ⟨_, h.1, rfl, h.2⟩

/-- Select the least tested depth minimizing the geometric mean of the scores on the
tuning cohort. The score may be a cost or any other nonnegative loss to minimize.
For an empty tuning cohort every mean is one, so the least tested depth is selected. -/
noncomputable def selectDepth (depths : Finset ℕ) (hd : depths.Nonempty)
    (tuning : Finset Instance) (score : ℕ → Instance → ℝ≥0) : ℕ :=
  leastMinimizer depths hd (fun d => geometricMean tuning (score d))

/-- The selected depth is tested and minimizes the tuning summary over the tested depths. -/
theorem select_depth_spec {depths : Finset ℕ} (hd : depths.Nonempty)
    (tuning : Finset Instance) (score : ℕ → Instance → ℝ≥0) :
    selectDepth depths hd tuning score ∈ depths ∧
      ∀ d ∈ depths, geometricMean tuning (score (selectDepth depths hd tuning score)) ≤
        geometricMean tuning (score d) :=
  least_minimizer_spec hd _

/-- Per-instance cost after restart selection at the given budget and for the specified
target. Settings can encode both the method and its evaluated depth. -/
noncomputable def selectedCost [LinearOrder Start] (starts : Instance → Finset Start)
    (hs : ∀ i, (starts i).Nonempty) (budget : ℕ) (target : Target)
    (record : Setting → Instance → Start → ℕ → RunObservation Target)
    (setting : Setting) (i : Instance) : ℝ≥0 :=
  (selectedRun (starts i) (hs i) budget (record setting i)).targetCost target

/-- For two settings evaluated on the same cohort, at the same checkpoint and for the
same target, a uniform upper bound on paired cost ratios bounds the ratio of geometric
mean costs. The baseline costs must be positive on the cohort. -/
theorem fixed_budget_cost_ratio_le [LinearOrder Start] (cohort : Finset Instance)
    (hc : cohort.Nonempty) (starts : Instance → Finset Start)
    (hs : ∀ i, (starts i).Nonempty) (budget : ℕ) (target : Target)
    (record : Setting → Instance → Start → ℕ → RunObservation Target)
    (candidate baseline : Setting) (factor : ℝ≥0)
    (hbase : ∀ i ∈ cohort, 0 < selectedCost starts hs budget target record baseline i)
    (hfactor : ∀ i ∈ cohort, selectedCost starts hs budget target record candidate i ≤
      factor * selectedCost starts hs budget target record baseline i) :
    geometricMean cohort (selectedCost starts hs budget target record candidate) /
        geometricMean cohort (selectedCost starts hs budget target record baseline) ≤ factor := by
  rw [← geometric_mean_div]
  calc
    _ ≤ geometricMean cohort (fun _ => factor) :=
      geometric_mean_le cohort fun i hi => (div_le_iff₀ (hbase i hi)).mpr (hfactor i hi)
    _ = factor := by
      unfold geometricMean
      rw [Finset.prod_const, NNReal.pow_rpow_inv_natCast _ hc.card_ne_zero]

end Qatlib.Foundations.ProbabilityCore.EmpiricalStats
