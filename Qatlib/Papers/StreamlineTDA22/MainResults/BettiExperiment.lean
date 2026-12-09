/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.BettiReadout
public import Qatlib.Papers.StreamlineTDA22.MainResults.RankConfidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Persistent Betti estimation from measured projector circuits

[StreamlineTDA22], Corollary 3.1 combines two projector-amplitude
experiments. Here each input is a concrete unitary, its selected Born
event, and a certified corner and prepared state. The product of the
independent record laws controls the error of the reconstructed rank.
-/

set_option autoImplicit false

open Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- One normalized-projector experiment of [StreamlineTDA22], Theorem 3.
The preparation and measurement are part of the experiment; the ideal
projector and corner specify its target and the error interface. -/
structure RankExperiment (I : Type) (E : Type*) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Number of phase-estimation outcomes. -/
  steps : ℕ
  /-- The phase-estimation register has at least two outcomes. -/
  steps_ge : 2 ≤ steps
  /-- Actual unitary state preparation on the full register. -/
  prepare : Matrix I I ℂ
  /-- Input basis state for the preparation. -/
  initial : I
  /-- Selected ancilla measurement event. -/
  marked : Finset I
  /-- The preparation preserves quantum norm. -/
  unitary : prepare ∈ Matrix.unitaryGroup I ℂ
  /-- The ideal projector is the orthogonal projection onto this subspace. -/
  space : Submodule ℂ E
  /-- The ideal target subspace admits orthogonal projection. -/
  projection : space.HasOrthogonalProjection
  /-- Actual encoded block corner, before rescaling. -/
  corner : E →L[ℂ] E
  /-- Ideal state on the unpadded system register. -/
  targetState : E
  /-- Actually prepared state on the unpadded system register. -/
  prepState : E
  /-- The actually prepared state is normalized. -/
  prep_norm : ‖prepState‖ = 1
  /-- The measured ancilla amplitude is the norm of the encoded corner action. -/
  born : Real.sqrt (MeasureProb (preparedAAState prepare initial) marked) = ‖corner prepState‖
  /-- Positive block normalization factor. -/
  scale : ℝ
  /-- The block normalization factor is positive. -/
  scale_pos : 0 < scale

namespace RankExperiment

variable {I : Type} {E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Norm of the ideal projected state. -/
noncomputable def target (x : RankExperiment I E) : ℝ :=
  letI := x.projection
  ‖x.space.starProjection x.targetState‖

/-- Conditions on an experiment's errors for a requested additive precision. -/
def Accurate (x : RankExperiment I E) (ε : ℝ) : Prop :=
  letI := x.projection
  ‖x.prepState - x.targetState‖ ≤ ε / 4 ∧
    ‖(x.scale : ℂ) • x.corner - x.space.starProjection‖ ≤ ε / 4 ∧
    3 * (Real.pi / (x.steps : ℝ)) ≤ ε / (2 * x.scale)

/-- Finite joint law of the fresh-copy phase-estimation records. -/
noncomputable def records (x : RankExperiment I E) (η : ℝ) :
    FinDist (Fin (2 * repeatPairs η + 1) → Fin x.steps) :=
  let p := aeLaw x.steps x.prepare x.initial x.marked x.unitary x.steps_ge
  { prob := p.probOf
    nonneg := fun _ => Finset.prod_nonneg fun _ _ => p.nonneg _
    sum_one := p.sum_probOf _ }

/-- Rescale the measured amplitudes and take their median. -/
noncomputable def decode (x : RankExperiment I E) (η : ℝ)
    (ω : Fin (2 * repeatPairs η + 1) → Fin x.steps) : ℝ :=
  sortedBlockMedian (repeatPairs η) (fun i => x.scale * Real.sqrt (aeEstimate x.steps (ω i)))

/-- The genuine record law has the stated accuracy mass and per-run mark count. -/
theorem records_good [CompleteSpace E] (x : RankExperiment I E) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 < η) (hx : x.Accurate ε) :
    QueryCount (countedAECircuit x.steps x.prepare x.initial) = x.steps - 1 ∧
      1 - η ≤ mass (x.records η) (fun ω => |x.decode η ω - x.target| ≤ ε) := by
  let hproj := x.projection
  obtain ⟨hcost, hfail⟩ := rank_ae_confident x.steps x.steps_ge x.prepare x.initial
    x.marked x.unitary x.space x.corner x.targetState x.prepState x.scale_pos hε hη
    x.prep_norm hx.1 hx.2.1 x.born hx.2.2
  have hprob : mass (x.records η) (fun ω => ε < |x.decode η ω - x.target|) ≤ η := hfail
  have hsum := mass_complement (x.records η) (fun ω => |x.decode η ω - x.target| ≤ ε)
  simp only [not_le] at hsum
  exact ⟨hcost, by linarith⟩

end RankExperiment

/-- The two actual experiments of [StreamlineTDA22], Corollary 3.1 give the
claimed persistent-rank accuracy from independently measured records.
`B` is an available upper bound on the positive target rank; the corner
and state errors are charged at the two separate precisions. -/
theorem measured_betti {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : RankExperiment I E) (y : RankExperiment J F) {D s β B Δ η : ℝ}
    (hs : 0 < s) (hsD : s ≤ D) (hβs : β ≤ s) (hβB : β ≤ B)
    (hΔ : 0 < Δ) (hΔβ : Δ ≤ β) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hx : x.target = Real.sqrt (s / D)) (hy : y.target = Real.sqrt (β / s))
    (hX : x.Accurate ((Δ / (8 * B)) * Real.sqrt (s / D)))
    (hY : y.Accurate (Δ / (8 * Real.sqrt (s * B)))) :
    QueryCount (countedAECircuit x.steps x.prepare x.initial) = x.steps - 1 ∧
    QueryCount (countedAECircuit y.steps y.prepare y.initial) = y.steps - 1 ∧
      1 - η ≤ mass ((x.records (η / 2)).independentPair (y.records (η / 2)))
        (fun z => |bettiReadout D (x.decode (η / 2) z.1) (y.decode (η / 2) z.2) - β| ≤ Δ) := by
  have hB := (hΔ.trans_le hΔβ).trans_le hβB
  have hη₂ : 0 < η / 2 := by positivity
  obtain ⟨hxCost, hxGood⟩ := x.records_good (by positivity) hη₂ hX
  obtain ⟨hyCost, hyGood⟩ := y.records_good (by positivity) hη₂ hY
  rw [hx] at hxGood
  rw [hy] at hyGood
  exact ⟨hxCost, hyCost, betti_pair (x.records (η / 2)) (y.records (η / 2))
    (x.decode (η / 2)) (y.decode (η / 2)) D s β B Δ η
    hs hsD hβs hβB hΔ hΔβ hη₁ hxGood hyGood⟩

end Qatlib.Papers.StreamlineTDA22.MainResults
