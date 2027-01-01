/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Ratio
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihood
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An additive tolerance for the printed approximation ratio

Section V compares an expected cut with the optimum, then asks for
a string. Keeping the exact value of the tree optimum provides
a positive tolerance for the measured score. The successful record
event contains a single sample that competes with every cut.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Cubic

open SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The margin between the exact constant and the printed threshold
pays for a loss of 1/20000 per vertex. -/
theorem density_margin {s t k : ℝ} (h : feasible s t k) :
    0.6924 * budget s t k + 1/20000 ≤ density s t k (edgeValue costAngle mixerAngle) := by
  have hp : 0 ≤ guarantee - 0.6924 := by linarith only [guarantee_bounds.1]
  linarith only [mul_le_mul_of_nonneg_left h.budget_ge hp,
    guarantee_bounds.1,fixed_bound s t k h]

/-- For a nonempty graph, scores within n/20000 of the fixed-angle
mean meet the printed ratio simultaneously against every assignment. -/
theorem fixed_margin {V : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 3)
    (F : Sym2 V → ℝ)
    (hf : ∀ e ∈ G.edgeFinset, F e = edgeValue costAngle mixerAngle (commonCount G e))
    (x : V → Bool) :
    0.6924 * cut G.edgeFinset x ≤ (∑ e ∈ G.edgeFinset, F e) - (Fintype.card V:ℝ)/20000 := by
  obtain ⟨hs,he,hc⟩ := normalize hd F _ hf x
  rw [he]
  linarith only [hc,mul_le_mul_of_nonneg_left (density_margin hs)
    (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)]

/-- With m = 3n/2 and δ = n/20000, the logarithmic sampling budget
in Section II has this explicit sufficient coefficient. -/
theorem scaled_repetitions {n m s : ℝ} (hn : 0 < n) (hm : m = 3*n/2) :
    Real.log s * (m + n/20000) / (n/20000) = 30001 * Real.log s := by
  rw [hm]
  field_simp
  ring

/-- Transfer any finite-record success estimate for a score threshold
to a single observed string with the printed approximation ratio. -/
theorem ratio_event {X : Type} [Fintype X] (P : FinDist X) (score : X → ℝ)
    {F δ u : ℝ} {r : ℕ} (hm : ∀ x, 0.6924 * score x ≤ F - δ)
    (h : u ≤ P.probEvent (fun ω : Fin r → X => ∃ i, F - δ ≤ score (ω i))) :
    u ≤ P.probEvent (fun ω : Fin r → X => ∃ i, ∀ x, 0.6924 * score x ≤ score (ω i)) := by
  refine h.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,fun x => (hm x).trans hi⟩
  · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => P.nonneg _

end Qatlib.Papers.QAOAOrig14.MainResults.Cubic
