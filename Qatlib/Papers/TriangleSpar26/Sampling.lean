/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Flows.MotifCuts.PairExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Triangle cut guarantees and implicit edge readout

[JiangPeng26], Section 4.2, keeps critical edges and tests a prescribed sampling
bit for each other edge. The implicit weight obtained from the accumulated
history equals direct iteration on that edge. A single step preserves a triangle's
expected product when its distinct edge draws are independent. The cut transfer
in the [locked version](https://arxiv.org/pdf/2606.06287v2), Fact F.4 and
Theorem 5.2, concerns a simultaneous guarantee on the resulting weighted graph.
The quantum generation of sampling bits and the simultaneous concentration
bound are separate inputs.
-/

open Qatlib.Concepts.MotifCuts.PairExpansion

namespace Qatlib.Papers.TriangleSpar26.Sampling

variable {V : Type*}

/-- Two collections of triangle instances agree on all shores within the stated relative error. -/
def RelativeCuts (old new : (V → Bool) → ℝ) (ε : ℝ) : Prop :=
  ∀ shore, (1 - ε) * old shore ≤ new shore ∧ new shore ≤ (1 + ε) * old shore

/-- Simultaneous relative cut accuracy is equivalent for triangle cuts and their pair expansions. -/
theorem relative_triangle_cuts_iff_expanded (T T' : Finset (Triple V))
    (w w' : V → V → ℝ) (ε : ℝ) :
    RelativeCuts (triangleCut T w) (triangleCut T' w') ε ↔
      RelativeCuts (expandedCut T w) (expandedCut T' w') ε := by
  constructor
  · intro h shore
    obtain ⟨hlo, hhi⟩ := h shore
    rw [expandedCut_eq_twice, expandedCut_eq_twice]
    constructor <;> nlinarith only [hlo, hhi]
  · intro h shore
    obtain ⟨hlo, hhi⟩ := h shore
    rw [expandedCut_eq_twice, expandedCut_eq_twice] at hlo hhi
    constructor <;> nlinarith only [hlo, hhi]

/-- A retained-edge lookup returns a critical-edge flag and a sampling bit. -/
structure EdgeRound where
  critical : Bool
  drawn : Bool

/-- The critical branch always retains the edge. -/
def EdgeRound.retains (r : EdgeRound) : Bool := r.critical || r.drawn

/-- The explicit one-round update of a single original edge weight. -/
noncomputable def updateWeight (p w : ℝ) (r : EdgeRound) : ℝ :=
  if r.critical then w else if r.drawn then w / p else 0

/-- A query to the final implicit representation reads the history of a single edge. -/
noncomputable def implicitWeight (p w : ℝ) (history : List EdgeRound) : ℝ :=
  if history.all EdgeRound.retains then w / p ^ (history.countP fun r => !r.critical) else 0

/-- The per-edge implicit query agrees exactly with the explicit round-by-round update. -/
theorem implicit_eq_iterated (p w : ℝ) (history : List EdgeRound) :
    implicitWeight p w history = history.foldl (updateWeight p) w := by
  induction history generalizing w with
  | nil => simp [implicitWeight]
  | cons r rs ih =>
    rw [List.foldl_cons, ← ih]
    rcases r with ⟨critical, drawn⟩
    cases critical <;> cases drawn <;>
      simp [implicitWeight, updateWeight, EdgeRound.retains, pow_succ, div_div, mul_comm]

/-- Original weight access and the two stored bit responses per round and edge. -/
structure HistoryAccess (E : Type*) (rounds : ℕ) where
  originalWeight : E → ℝ
  criticalBit : E → Fin rounds → Bool
  samplingBit : E → Fin rounds → Bool

/-- The histories returned for an edge in iteration order. -/
def HistoryAccess.readHistory {E : Type*} {rounds : ℕ} (A : HistoryAccess E rounds) (e : E) :
    List EdgeRound :=
  List.ofFn fun i => ⟨A.criticalBit e i, A.samplingBit e i⟩

/-- The weight readout uses one original weight response and two bit responses per round. -/
noncomputable def HistoryAccess.readWeight {E : Type*} {rounds : ℕ}
    (A : HistoryAccess E rounds) (p : ℝ) (e : E) : ℝ × ℕ :=
  let history := A.readHistory e
  (implicitWeight p (A.originalWeight e) history, 1 + 2 * history.length)

/-- The addressed implicit readout returns the iterated weight with its response count. -/
theorem HistoryAccess.readWeight_spec {E : Type*} {rounds : ℕ} (A : HistoryAccess E rounds)
    (p : ℝ) (e : E) : A.readWeight p e =
      ((A.readHistory e).foldl (updateWeight p) (A.originalWeight e), 1 + 2 * rounds) := by
  simp [HistoryAccess.readWeight, implicit_eq_iterated, HistoryAccess.readHistory]

/-- Expectation over a single Bernoulli sampling bit. -/
noncomputable def bernoulliMean (p : ℝ) (f : Bool → ℝ) : ℝ :=
  p * f true + (1 - p) * f false

/-- One independent draw preserves the expected edge weight for either critical flag. -/
theorem mean_updateWeight (p w : ℝ) (hp : p ≠ 0) (critical : Bool) :
    bernoulliMean p (fun drawn => updateWeight p w ⟨critical, drawn⟩) = w := by
  cases critical
  · simp [bernoulliMean, updateWeight]
    field_simp
  · simp [bernoulliMean, updateWeight]
    ring

/-- A constant factor can be taken out of a Bernoulli expectation. -/
private theorem mean_mul (p c : ℝ) (f : Bool → ℝ) :
    bernoulliMean p (fun b => c * f b) = c * bernoulliMean p f := by
  unfold bernoulliMean
  ring

/-- A constant right factor can be taken out of a Bernoulli expectation. -/
private theorem mean_mul_right (p c : ℝ) (f : Bool → ℝ) :
    bernoulliMean p (fun b => f b * c) = bernoulliMean p f * c := by
  unfold bernoulliMean
  ring

/-- In one round the three independent edge draws preserve the expected motif product. -/
theorem mean_triangle_product (p a b c : ℝ) (hp : p ≠ 0) (ca cb cc : Bool) :
    bernoulliMean p (fun i => bernoulliMean p (fun j => bernoulliMean p (fun k =>
      (updateWeight p a ⟨ca, i⟩ * updateWeight p b ⟨cb, j⟩) * updateWeight p c ⟨cc, k⟩))) =
        a * b * c := by
  simp only [mean_mul, mean_mul_right, mean_updateWeight _ _ hp]

end Qatlib.Papers.TriangleSpar26.Sampling
