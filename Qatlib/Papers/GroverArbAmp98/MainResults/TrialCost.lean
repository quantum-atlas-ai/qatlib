/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials
public import Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutAndRestart

@[expose] public section

/-!
# Repetition and oracle charges for integer Grover trials

The factor four in arXiv:quant-ph/9807027v2, p. 5, compares the
number of experiments to the reciprocal continuous peak. We give
separate bounds for preparations, phase queries and a supplied
per-readout verification cost. Query budgets charge both experiments
at the larger of the two possible spacings. They remain upper bounds
when a trial stops early. Independent pairs can be repeated only
when hits are recognizable.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost

open Filter
open scoped Topology
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SearchStopping.RestartLaw
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials

variable {r m : ℕ} {ι : Type} [Fintype ι]

/-- An allowance for the two actual query words and two checks, excluding
the cost of manufacturing either input state. -/
def cap (r m start check : ℕ) : ℕ :=
  2 * start + lower (frequency r m) + 1 + 2 * check

/-- Each of the two possible pairs uses at most the budgeted query count. -/
theorem actual_queries (r m t check : ℕ) (b : Bool) :
    let j := lower (frequency r m) + b.toNat
    QueryCount (RepeatCircuit (arbitraryIteration r m) t) +
      QueryCount (RepeatCircuit (arbitraryIteration r m) (t + j)) + 2 * check ≤ cap r m t check := by
  intro j
  have h (i : ℕ) : QueryCount (RepeatCircuit (arbitraryIteration r m) i) = i := by
    rw [queryCount_repeatCircuit]
    exact Nat.mul_one _
  rw [h, h]
  unfold cap j
  cases b <;> simp <;> omega

/-- One pair at zero starting offset costs order `√(N/r)` phase queries
plus a fixed fee for the two membership checks. -/
theorem cap_bound (hr : 1 ≤ r) (hrm : r ≤ m) (t check : ℕ) :
    (cap r m t check : ℝ) ≤ 2 * (t : ℝ) +
      Real.pi / 4 * Real.sqrt (((r + m : ℕ) : ℝ) / r) + 1 + 2 * check := by
  have h := gap_bound hr hrm
  unfold cap
  push_cast at h ⊢
  linarith

/-- Charge `c` per independent experiment or experiment pair up to and
including the first successful one. -/
def expected (p c : ℝ) : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * c * ((1 - p) ^ j * p)

private theorem retry_bound {p peak c : ℝ} (hpos : 0 < peak) (hp : peak / 2 ≤ p)
    (hu : p ≤ 1) (hc : 0 ≤ c) : expected p c ≤ 2 * c / peak := by
  have hh : 0 < p := by linarith
  rw [expected, geometric_restart_expectation p c hh hu, div_le_div_iff₀ hh hpos]
  linarith only [mul_le_mul_of_nonneg_left hp hc]

/-- The fourfold comparison and a separate phase-query/verification
allowance hold for fresh independent draws from any fixed finite ensemble.
The miss probability after `j` independent pairs tends to zero. -/
theorem ensemble_restart (hr : 1 ≤ r) (hrm : r ≤ m) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∑ i, μ i = 1) (x : ι → Amps r m)
    (hx : ∀ i, probMarked (x i) + probUnmarked (x i) = 1)
    (hpos : 0 < mean μ x Pmax) (t check : ℕ) :
    let P := mean μ x Pmax
    let p := pairSuccess (firstMass μ x t) (secondMass μ x t)
    0 < p ∧ p ≤ 1 ∧ expected p 2 ≤ 4 / P ∧
      expected p (cap r m t check) ≤ 2 * cap r m t check / P ∧
      expected (mean μ x Pav) 1 ≤ 2 / P ∧
      (∀ j : ℕ, (1 - p) ^ j ≤ (1 - P / 2) ^ j) ∧
      Tendsto (fun j : ℕ => (1 - p) ^ j) atTop (𝓝 0) := by
  intro P p
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := ensemble_success hr hrm hμ hm x hx t
  have hb : P / 2 ≤ p := h₀.trans (h₁.trans h₂)
  have hp : 0 < p := (half_pos hpos).trans_le hb
  have hu : p ≤ 1 := h₃
  refine ⟨hp, hu, ?_, retry_bound hpos hb hu (Nat.cast_nonneg _), ?_,
    fun j => pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) j,
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (by linarith)⟩
  · simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using retry_bound hpos hb hu (by norm_num : (0 : ℝ) ≤ 2)
  · simpa using retry_bound hpos h₀ (h₁.trans (h₂.trans hu)) zero_le_one

/-- For a fixed input the benchmark is the paper's upper envelope. -/
theorem fourfold (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (hpos : 0 < Pmax x) (t : ℕ) :
    expected (pairSuccess (read x t) (second x t)) 2 ≤ 4 / Pmax x := by
  obtain ⟨hp,hu⟩ := fixed_success hr hrm x hx t
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using retry_bound hpos hp hu (by norm_num : (0 : ℝ) ≤ 2)

/-- When the means are available, the rounded first peak has at least
half the envelope. Its repetition cost uses the real success of that
integer run. This includes an integral peak as a special case. -/
theorem known_means (hr : 1 ≤ r) (hrm : r ≤ m) (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (hpos : 0 < Pmax x) (check : ℕ) :
    let t := roundedPeakIterations x
    Pmax x / 2 ≤ read x t ∧ expected (read x t) 1 ≤ 2 / Pmax x ∧
    expected (read x t) (t + check : ℕ) ≤ 2 * ((t + check : ℕ) : ℝ) / Pmax x := by
  intro t
  have ht : 2 * (r : ℝ) / ((r + m : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 2 * r ≤ r + m)
  have hp : Pmax x / 2 ≤ read x t := by
    rw [(read_cost hr (hr.trans hrm) x t).1]
    refine le_trans ?_ (rounded_peak_success_and_iterations hr hrm x).1
    rw [Pmax_eq]
    linarith only [DeltaP_le_Pav x, mul_le_of_le_one_left (DeltaP_nonneg x) ht]
  have hb := read_bounds hr (hr.trans hrm) x hx t
  have hu := hb.2.1.trans hb.2.2
  exact ⟨hp, by simpa using retry_bound hpos hp hu zero_le_one,
    retry_bound hpos hp hu (Nat.cast_nonneg _)⟩

/-- If the continuous peak is zero no integer readout can ever succeed. -/
theorem zero_peak (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (hz : Pmax x = 0) (t : ℕ) :
    read x t = 0 := by
  obtain ⟨hl,hu,_⟩ := read_bounds hr hm x hx t
  exact le_antisymm (hu.trans_eq hz) hl

end Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost
