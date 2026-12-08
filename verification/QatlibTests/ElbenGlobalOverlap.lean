module

public import Qatlib.Papers.ElbenRandMeas19.MainResults.GlobalOverlap
import Mathlib.Tactic.NormNum

/-! # Pure and orthogonally supported inputs to global randomized overlap estimation -/

set_option autoImplicit false
namespace QatlibTests.ElbenGlobalOverlap

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ElbenRandMeas19.MainResults

variable {S : Type} [Fintype S] {D : ℕ} (hD : 0 < D) (μ : FinDist S) (U : S → Operator D)
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (h2 : ∀ b : Fin D, HasProjectiveMoment μ (fun s => ensembleProjector U (s,b)))

include hD h2

/-- Two preparations of the same pure state have mean collision score one. -/
public theorem pure_score (ρ : Operator D) (hρ : IsDensityOperator ρ) (pure : ρ*ρ=ρ) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU ρ hρ)).expect
      (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) = 1 := by
  rw [global_born_overlap hD μ U hU h2 ρ ρ hρ hρ, pure, hρ.2]
  norm_num

/-- Two orthogonally supported input states have mean collision score zero. -/
public theorem orthogonal_score (ρ σ : Operator D) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (orthogonal : ρ*σ=0) :
    (sharedSettingPair μ (rotatedBornLaw U hU ρ hρ) (rotatedBornLaw U hU σ hσ)).expect
      (fun z => if z.2.1=z.2.2 then (D:ℝ) else -1) = 0 := by
  rw [global_born_overlap hD μ U hU h2 ρ σ hρ hσ, orthogonal]
  simp

end QatlibTests.ElbenGlobalOverlap
